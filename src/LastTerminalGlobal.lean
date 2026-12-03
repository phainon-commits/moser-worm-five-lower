import LastTerminals
import LastFanUnified
open MoserWorm MoserWorm.GlobalStrict.Four
namespace FifthStrict.LastCaps

theorem terminal_0 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 0) p) : budget < normArea5 p w := by
  apply exclude_with_lower_0 p w source
  have h := LastFan.all_actual_lower 0 p source
  norm_num [LastFan.archivedLower, LastFan.mantissas, Matrix.cons_val_two] at h ⊢
  exact h
#print axioms terminal_0

theorem terminal_1 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 1) p) : budget < normArea5 p w := by
  apply exclude_with_lower_1 p w source
  have h := LastFan.all_actual_lower 1 p source
  norm_num [LastFan.archivedLower, LastFan.mantissas, Matrix.cons_val_two] at h ⊢
  exact h
#print axioms terminal_1

theorem terminal_2 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 2) p) : budget < normArea5 p w := by
  apply exclude_with_lower_2 p w source
  have h := LastFan.all_actual_lower 2 p source
  norm_num [LastFan.archivedLower, LastFan.mantissas, Matrix.cons_val_two] at h ⊢
  exact h
#print axioms terminal_2
theorem all_terminals (k : Fin 3) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes k) p) : U4+1/2^32 < normArea5 p w := by
  fin_cases k
  · exact terminal_0 p w source
  · exact terminal_1 p w source
  · exact terminal_2 p w source
#print axioms all_terminals
end FifthStrict.LastCaps

