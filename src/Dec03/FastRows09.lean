import Dec03.FastScope
import Coverage.GlobalData.FiveArea_0244
import Coverage.GlobalData.FiveArea_0290
import Coverage.GlobalData.FiveArea_0291
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.Endpoint
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FastRows09
def b4330 : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
theorem cert4330 : fast b4330 := .inr (.inr (.inr ⟨(0,1,6,8),by decide +kernel⟩))
def b17836 : Box := [(9432317002704587,14148475504056880),(424454265121706416,431528502873734856),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15980699739126975),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
theorem cert17836 : fast b17836 := .inr (.inr (.inr ⟨(0,1,6,8),by decide +kernel⟩))
def b35281 : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(221069929750888758,222838489188895868),(-23117422743655867,-21757574346970227),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(12916323731298582,15205606464250480),(-5439393586742557,-2719696793371279),(4449075807689817,8610882487532388)]
theorem cert35281 : fast b35281 := .inr (.inr (.inr ⟨(6,8,1,2),by decide +kernel⟩))
def b35321 : Box := [(73100456770960552,74279496396298625),(346637649849393573,353711887601422013),(208690013684838987,212227132560853208),(23117422743655865,24477271140341504),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-8610882487532389,-4669442341776608),(-2719696793371279,0),(-12625800482504584,-8610882487532389)]
theorem cert35321 : fast b35321 := .inr (.inr (.inr ⟨(0,3,2,4),by decide +kernel⟩))
def r244_30 : Row := (FiveArea_0244[30]?).getD ⟨[],#[],.retained 0⟩
theorem cr244_30 : r244_30.cuts.toList = [b4330] := by rfl
theorem ruler244_30 : ∀ b ∈ r244_30.cuts.toList, fast b := by
  intro b selected
  rw [cr244_30] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert4330
def r244_118 : Row := (FiveArea_0244[118]?).getD ⟨[],#[],.retained 0⟩
theorem cr244_118 : r244_118.cuts.toList = [b17836] := by rfl
theorem ruler244_118 : ∀ b ∈ r244_118.cuts.toList, fast b := by
  intro b selected
  rw [cr244_118] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert17836
def r290_215 : Row := (FiveArea_0290[215]?).getD ⟨[],#[],.retained 0⟩
theorem cr290_215 : r290_215.cuts.toList = [b35281] := by rfl
theorem ruler290_215 : ∀ b ∈ r290_215.cuts.toList, fast b := by
  intro b selected
  rw [cr290_215] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert35281
def r291_83 : Row := (FiveArea_0291[83]?).getD ⟨[],#[],.retained 0⟩
theorem cr291_83 : r291_83.cuts.toList = [b35321] := by rfl
theorem ruler291_83 : ∀ b ∈ r291_83.cuts.toList, fast b := by
  intro b selected
  rw [cr291_83] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert35321
def actualRows : List Row := [r244_30,r244_118,r290_215,r291_83]
theorem signedRows : AllRows actualRows := by
  apply rows_of_fast
  intro r selected
  simp only [actualRows,List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl
  · exact ruler244_30
  · exact ruler244_118
  · exact ruler290_215
  · exact ruler291_83
#print axioms signedRows
end FastRows09
end FifthStrict.Endpoint
