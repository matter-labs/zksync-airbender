use non_determinism_source::CSRBasedSource;
use riscv_common::exit_execution_recursion_extended;
use verifier_common::errors::PanicErrorCreator;

#[no_mangle]
extern "C" fn eh_personality() {}

#[link_section = ".init.rust"]
#[export_name = "_start_rust"]
unsafe extern "C" fn start_rust() -> ! {
    main()
}

unsafe fn workload() -> ! {
    let Ok((regs, counters)) = full_statement_verifier::unified_circuit_statement::verify_unified_circuit_recursion_layer_sec_100_compression_final_pessimistic_conjecture::<
        CSRBasedSource,
        PanicErrorCreator,
        { full_statement_verifier::verifier_common::USE_REDUCED_BLAKE2_ROUNDS },
    >(&mut CSRBasedSource);
    exit_execution_recursion_extended(&regs, &counters);
}

#[inline(never)]
fn main() -> ! {
    riscv_common::boot_sequence::init();
    unsafe { workload() }
}
