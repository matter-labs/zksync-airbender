module
public import Machine.RV32

@[expose] public section

/-! # Register names of the RISC-V C calling convention -/

namespace RV

namespace ABI
abbrev ra : Reg := 1   -- return address
abbrev sp : Reg := 2   -- stack pointer
abbrev a0 : Reg := 10  -- first argument / result
abbrev a1 : Reg := 11  -- second argument / result
end ABI

end RV
