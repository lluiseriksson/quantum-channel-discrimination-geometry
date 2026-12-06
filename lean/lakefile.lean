import Lake
open Lake DSL

package «quantum-channel-discrimination» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «QuantumChannelDiscrimination» where
  roots := #[`QuantumChannelDiscrimination]
