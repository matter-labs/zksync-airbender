#pragma once

#include "common.cuh"

using namespace ::airbender::trace::witness;

namespace airbender::trace::witness::tables {

constexpr unsigned ROM_BYTE_SIZE_LOG2 = 22;

enum TableType : u16 {
  ZeroEntry = 0,
  RegIsZero,
  JumpCleanupOffset,
  GetSignExtensionByte,
  Xor = 4,
  U16GetSign,
  Or = 6,
  And = 7,
  TruncateShiftAmountAndRangeCheck8,
  ShiftImplementationOverBytes,
  RangeCheck8x8,
  AndNot,
  U16GetSignAndHighByte,
  MemoryOffsetGetBits,
  MemoryLoadGetSigns,
  RomAddressSpaceSeparator,
  RomRead,
  Xor3,
  Xor4,
  Xor7,
  Xor9,
  Xor12,
  RangeCheck9x9,
  RangeCheck10x10,
  RangeCheck11,
  RangeCheck12,
  RangeCheck13,
  U16SelectByteAndGetByteSign,
  BlakeGFunctionControlLookup,
  StoreByteSourceContribution,
  StoreByteExistingContribution,
  ConditionalJmpBranchSlt,
  MemoryGetOffsetAndMaskWithTrap,
  MemoryLoadHalfwordOrByte,
  AlignedRomRead,
  MemStoreClearOriginalRamValueLimb,
  MemStoreClearWrittenValueLimb,
  KeccakPermutationIndices,
  XorSpecialIota,
  AndN,
  RotL,
  U16GetLowByte,
  LoadHalfwordSignextend,
  LoadByteSignextend,
  LoadHalfwordRomRead,
  LoadByteRomRead,
  Decoder,
  XorRotate16,
  XorRotate12,
  XorRotate8,
  XorRotate7,
  ConditionalJmpBranchSltUnified,
  WideXor,
  WideOr,
  WideAnd,
  Xor8WithCarry,
  Xor7WithCarry,
  Xor4x3,
  KeccakXorSplit,
  KeccakThetaRhoControl,
  KeccakThetaRhoDIndices,
  KeccakRot1XorNibble,
  KeccakColumnParityIndices,
  KeccakColumnParityControl,
  KeccakXor5Nibble,
  KeccakChi5,
  KeccakChi5Control,
  DynamicPlaceholder,
};

template <typename F> struct witness_table_key;

template <unsigned K, typename F> DEVICE_FORCEINLINE void keys_into_binary_keys(const F keys[K], u32 binary_keys[K]) {
#pragma unroll
  for (unsigned i = 0; i < K; i++)
    binary_keys[i] = witness_table_key<F>::to_u32(keys[i]);
}

template <unsigned... SHIFTS> DEVICE_FORCEINLINE u32 index_for_binary_keys(const u32 keys[sizeof...(SHIFTS)]) {
  constexpr u32 shifts[sizeof...(SHIFTS)] = {SHIFTS...};
  u32 result = shifts[0] ? keys[0] << shifts[0] : keys[0];
#pragma unroll
  for (unsigned i = 1; i < sizeof...(SHIFTS); i++)
    result |= shifts[i] ? keys[i] << shifts[i] : keys[i];
  return result;
}

template <> DEVICE_FORCEINLINE u32 index_for_binary_keys<0>(const u32 keys[1]) { return keys[0]; }

template <unsigned... SHIFTS, typename F> DEVICE_FORCEINLINE u32 index_for_keys(const F keys[sizeof...(SHIFTS)]) {
  u32 binary_keys[sizeof...(SHIFTS)];
  keys_into_binary_keys<sizeof...(SHIFTS)>(keys, binary_keys);
  return index_for_binary_keys<SHIFTS...>(binary_keys);
}

template <unsigned... SHIFTS, typename F>
  requires(sizeof...(SHIFTS) == 1 && ((SHIFTS == 0) && ...))
DEVICE_FORCEINLINE u32 index_for_keys(const F keys[1]) {
  return witness_table_key<F>::to_u32(keys[0]);
}

template <unsigned K, unsigned V, typename F> struct TableDriver {
  const F *tables;
  const unsigned stride;
  const u32 *offsets;

  DEVICE_FORCEINLINE u32 get_absolute_index(const TableType table_type, const u32 index) const { return offsets[table_type] + index; }

  DEVICE_FORCEINLINE void set_values_from_tables(const u32 absolute_index, F *values) const {
    // `V == 0` (tables with no value columns) makes `i < V` a pointless
    // unsigned-vs-zero comparison; `if constexpr` elides the instantiation
    // (also keeping `col_offset`/`row` from going unused).
    if constexpr (V > 0) {
      const unsigned col_offset = absolute_index / (stride - 1) * (1 + K + V) + K;
      const unsigned row = absolute_index % (stride - 1);
#pragma unroll
      for (unsigned i = 0; i < V; i++) {
        const unsigned col = i + col_offset;
        const unsigned idx = col * stride + row;
        values[i] = tables[idx];
      }
    }
  }

  static DEVICE_FORCEINLINE u32 get_relative_index(const TableType table_type, const F keys[K]) {
    switch (table_type) {
    case ZeroEntry:
      return 0;
    case RegIsZero:
    case JumpCleanupOffset:
    case GetSignExtensionByte:
    case U16GetSign:
    case U16GetSignAndHighByte:
    case MemoryOffsetGetBits:
    case MemoryLoadGetSigns:
    case RomAddressSpaceSeparator:
    case RangeCheck11:
    case RangeCheck12:
    case RangeCheck13:
    case U16SelectByteAndGetByteSign:
    case BlakeGFunctionControlLookup:
    case ConditionalJmpBranchSlt:
    // Unified rs2-sign-split table: single 7-bit packed key (rs2_sign || rs1_sign ||
    // unsigned_lt || eq || funct3) that is itself the relative row index.
    case ConditionalJmpBranchSltUnified:
    case MemoryGetOffsetAndMaskWithTrap:
    case MemoryLoadHalfwordOrByte:
    case MemStoreClearOriginalRamValueLimb:
    case MemStoreClearWrittenValueLimb:
    case KeccakPermutationIndices:
    case RotL:
    case U16GetLowByte:
    case LoadHalfwordSignextend:
    case LoadByteSignextend:
    case Decoder:
      return index_for_keys<0>(keys);
    // Subword ROM rows are ordered by word address, then by sign-extension and subword flags.
    case LoadHalfwordRomRead: {
      const u32 key = witness_table_key<F>::to_u32(keys[0]);
      const u32 address = key & ((1u << ROM_BYTE_SIZE_LOG2) - 1);
      const u32 signextend = (key >> ROM_BYTE_SIZE_LOG2) & 1;
      const u32 use_high_half = (key >> (ROM_BYTE_SIZE_LOG2 + 1)) & 1;
      return address | (signextend << 1) | use_high_half;
    }
    case LoadByteRomRead: {
      const u32 key = witness_table_key<F>::to_u32(keys[0]);
      const u32 address = key & ((1u << ROM_BYTE_SIZE_LOG2) - 1);
      const u32 signextend = (key >> ROM_BYTE_SIZE_LOG2) & 1;
      const u32 use_high_half = (key >> (ROM_BYTE_SIZE_LOG2 + 1)) & 1;
      const u32 use_high_byte = (key >> (ROM_BYTE_SIZE_LOG2 + 2)) & 1;
      return (address << 1) | (signextend << 2) | (use_high_half << 1) | use_high_byte;
    }
    case AlignedRomRead:
    case RomRead:
      // Word-only ROM tables are keyed by byte address but stored densely per word.
      // CPU lookup tables use `pc / 4` for the row index for both ids.
      return witness_table_key<F>::to_u32(keys[0]) >> 2;
    case Xor8WithCarry:
      return index_for_keys<8, 0, 16>(keys);
    case Xor7WithCarry:
      return index_for_keys<7, 0, 14>(keys);
    case Xor4x3:
      return index_for_keys<10, 7, 3, 0>(keys);
    case KeccakThetaRhoDIndices:
    case KeccakColumnParityIndices: {
      // Row zero is padding; active rows are ordered round-major, five iterations each.
      const u32 key = witness_table_key<F>::to_u32(keys[0]);
      return key == 0 ? 0 : 1 + ((key & 2047) >> 6) * 5 + ((key >> 3) & 7);
    }
    case KeccakThetaRhoControl:
    case KeccakColumnParityControl:
    case KeccakChi5Control: {
      const u32 control = witness_table_key<F>::to_u32(keys[0]);
      const u32 execute = witness_table_key<F>::to_u32(keys[1]);
      return execute == 0 ? 0 : 1 + (control >> 6) * 5 + ((control >> 3) & 7);
    }
    case KeccakXorSplit:
      return index_for_keys<0, 8, 16>(keys);
    case KeccakRot1XorNibble:
      return index_for_keys<0, 4, 8>(keys);
    case KeccakXor5Nibble:
    case KeccakChi5:
      return index_for_keys<0, 4, 8, 12, 16>(keys);
    case XorSpecialIota:
    case AndN:
      return index_for_keys<0, 8>(keys);
    case StoreByteSourceContribution:
    case StoreByteExistingContribution:
      return index_for_keys<0>(keys);
    case Xor3:
      return index_for_keys<3, 0>(keys);
    case Xor4:
      return index_for_keys<4, 0>(keys);
    case Xor7:
      return index_for_keys<7, 0>(keys);
    case Xor:
    case Or:
    case And:
    case TruncateShiftAmountAndRangeCheck8:
    case RangeCheck8x8:
    case AndNot:
    case XorRotate16:
    case XorRotate12:
    case XorRotate8:
    case XorRotate7:
    // Unified-only 4-output binop tables (a, b) -> (a OP b, 0, 0, 0); same
    // (a << 8) | b relative indexing as the narrow binops / XorRotate{r}.
    case WideXor:
    case WideOr:
    case WideAnd:
      return index_for_keys<8, 0>(keys);
    case Xor9:
    case RangeCheck9x9:
      return index_for_keys<9, 0>(keys);
    case RangeCheck10x10:
      return index_for_keys<10, 0>(keys);
    case Xor12:
      return index_for_keys<12, 0>(keys);
    case ShiftImplementationOverBytes:
      return index_for_keys<16, 8, 3, 0>(keys);
    default:
      __trap();
    }
  }

  DEVICE_FORCEINLINE u32 get_index_and_set_values(const TableType table_type, const F keys[K], F *values) const {
    const u32 relative_index = get_relative_index(table_type, keys);
    const u32 absolute_index = get_absolute_index(table_type, relative_index);
    set_values_from_tables(absolute_index, values);
    return absolute_index;
  }
};

} // namespace airbender::trace::witness::tables
