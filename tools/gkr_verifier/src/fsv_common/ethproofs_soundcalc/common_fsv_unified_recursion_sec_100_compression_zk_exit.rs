use non_determinism_source::CSRBasedSource;
use riscv_common::exit_execution_recursion_zk_extended;
use verifier_common::errors::PanicErrorCreator;

#[no_mangle]
extern "C" fn eh_personality() {}

#[link_section = ".init.rust"]
#[export_name = "_start_rust"]
unsafe extern "C" fn start_rust() -> ! {
    main()
}

unsafe fn workload() -> ! {
    // Same statement as the guest without `_zk_exit`; only the exit differs: the zero-knowledge
    // masking sequence runs after the outputs and the chain state are in their registers.
    let Ok((regs, counters)) = full_statement_verifier::unified_circuit_statement::verify_unified_circuit_recursion_layer_sec_100_compression_ethproofs_soundcalc::<
        CSRBasedSource,
        PanicErrorCreator,
        { full_statement_verifier::verifier_common::USE_REDUCED_BLAKE2_ROUNDS },
    >(&mut CSRBasedSource);
    exit_execution_recursion_zk_extended(&regs, &counters);
}

#[inline(never)]
fn main() -> ! {
    riscv_common::boot_sequence::init();
    unsafe { workload() }
}
