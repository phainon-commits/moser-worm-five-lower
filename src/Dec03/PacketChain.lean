import Dec03.RoutePacket
import Dec03.ClosedNative270a17854Window
import Dec03.Adaptive449Closed
import Dec03.Native455a1b9
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical
open WormCoverage.Historical.Later
namespace FifthStrict.DirectRoute

def checkAgainst (dest : Ledger) (known : List Box) (d : Packet) (b : Box) : Bool :=
  match decodePacket d with
  | none => false
  | some t => valid dest known t b

theorem evaluated (dest : Ledger) (known : List Box) (signed : Endpoint.AllClear known)
    (d : Packet) (b : Box) (ok : checkAgainst dest known d b = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : Endpoint.NativeInside p b) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  unfold checkAgainst at ok
  cases h : decodePacket d with
  | none => simp [h] at ok
  | some t => exact transfer _ _ signed t b (by simpa only [h] using ok) p w hit

def EmptyLedger : Ledger := fun _ => none

theorem evaluates_to_area (d : Packet) (b : Box) (ok : checkAgainst EmptyLedger [] d b = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : Endpoint.NativeInside p b) : U4 < normArea5 p w := by
  rcases evaluated EmptyLedger [] (by intro z hz; cases hz) d b ok p w hit with yes | ⟨k,v,absent,_⟩
  · exact yes
  · cases absent

def signedWindows : List Box :=
  [Native449a1b84.original, Native270a17854b17914.bxb17854_17914, Native455a1b9.bxb1_9]

theorem windows : Endpoint.AllClear signedWindows := by
  intro b found
  simp only [signedWindows,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl
  · exact Adaptive449Closed.fromFrozenRoot
  · exact ClosedNative270a17854.window
  · exact Native455a1b9.entire

def NoWindow (p : Placement) := ∀ b ∈ signedWindows, ¬ Endpoint.NativeInside p b

theorem noWindow_of_small (p : Placement) (w : ℂ ≃ᵢ ℂ) (small : normArea5 p w ≤ U4) :
    NoWindow p := fun b hb hit => (not_lt_of_ge small) (windows b hb p w hit)

-- Successive finite ledgers can be chosen to contain only reached keys.
def Step (a b : Ledger) (pins : List Box) : Prop :=
  ∀ k src, a k = some src → ∃ packet : Packet, checkAgainst b pins packet src = true

inductive Chain (pins : List Box) : Ledger → Ledger → Prop where
  | done (a : Ledger) : Chain pins a a
  | step {a b c : Ledger} : Step a b pins → Chain pins b c → Chain pins a c

theorem walk {pins : List Box} (signed : Endpoint.AllClear pins)
    {a b : Ledger} (chain : Chain pins a b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : member (nativeCoord p) a) : U4 < normArea5 p w ∨ member (nativeCoord p) b := by
  induction chain with
  | done => exact .inr hit
  | step first _ tail =>
    obtain ⟨k,src,found,inside⟩ := hit
    obtain ⟨d,ok⟩ := first k src found
    rcases evaluated _ pins signed d src ok p w inside with yes|next
    · exact .inl yes
    · exact tail next

theorem gap_of_packets (pins : List Box) (signed : Endpoint.AllClear pins)
    (start : Ledger) (path : Chain pins start EmptyLedger)
    (roots : ∀ (g j : Nat) (row : Row) (b : Box), Partition.partGroups[g]? = some row → row.cuts[j]? = some b →
       ∃ d, checkAgainst start pins d b = true) : U4 - Tight.tight ≤ mu5 - mu4 := by
  have allPose (g : FivePose) : U4 < area5 g := by
    by_contra! small
    obtain ⟨p,w,angles,equality⟩ := normalize_five g
    have cap := equality.trans_le small
    obtain ⟨row,list,j,b,found,inside⟩ := Partition.small_pose_in_part p w angles cap
    obtain ⟨group,located⟩ := List.getElem?_of_mem list
    obtain ⟨packet,ok⟩ := roots group j row b located found
    rcases evaluated start pins signed packet b ok p w inside with yes|h
    · exact (not_lt_of_ge cap) yes
    rcases walk signed path p w h with yes|⟨k,z,absent,_⟩
    · exact (not_lt_of_ge cap) yes
    · cases absent
  have h5 := le_mu5 U4 (fun g => (allPose g).le)
  have h4 := (mu4_le Upper.upperPose).trans Tight.actual_tight
  linarith
#print axioms windows
#print axioms gap_of_packets
end FifthStrict.DirectRoute

