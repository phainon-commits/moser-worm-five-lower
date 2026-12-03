import Dec03.FastScope
import Coverage.GlobalData.FiveArea_0024
import Coverage.GlobalData.FiveArea_0025
import Coverage.GlobalData.FiveArea_0044
import Coverage.GlobalData.FiveArea_0048
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.Endpoint
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FastRows03
def b500 : Box := [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-7642619376286838,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
theorem cert500 : fast b500 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def b513 : Box := [(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,5535876543431521),(-21757574346970227,-16318180760227671),(-2004263963766457,0),(-10138493393073296,-5439393586742557),(-8610882487532389,-4305441243766195)]
theorem cert513 : fast b513 := .inr (.inr (.inr ⟨(2,4,1,9),by decide +kernel⟩))
def b514 : Box := [(56593902016227524,58951981266903670),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,6209778618424614),(-21757574346970227,-16318180760227671),(-2704334474610363,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
theorem cert514 : fast b514 := .inr (.inr (.inr ⟨(2,4,1,9),by decide +kernel⟩))
def b516 : Box := [(56593902016227524,58951981266903670),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(4305441243766194,5817990671001294),(-21757574346970227,-16318180760227671),(-2726908677670565,0),(-10797435590968174,-5439393586742557),(-8610882487532389,-4305441243766195)]
theorem cert516 : fast b516 := .inr (.inr (.inr ⟨(2,4,1,9),by decide +kernel⟩))
def b17288 : Box := [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
theorem cert17288 : fast b17288 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def b17289 : Box := [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,14148475504056880),(0,5439393586742556),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
theorem cert17289 : fast b17289 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def b17290 : Box := [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,14148475504056880),(0,5439393586742556),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
theorem cert17290 : fast b17290 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def b19152 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17040160382538809,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]
theorem cert19152 : fast b19152 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def b19153 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]
theorem cert19153 : fast b19153 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def b27830 : Box := [(61310060517579817,63668139768255964),(198078657056796327,205152894808824767),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(-9722966071294181,-5439393586742557),(-7254654084227230,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
theorem cert27830 : fast b27830 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def b27831 : Box := [(61310060517579817,66026219018932111),(198078657056796327,205152894808824767),(0,14148475504056880),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
theorem cert27831 : fast b27831 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def b34272 : Box := [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,0),(-3767261088295421,-3229080932824647),(-16318180760227671,-10878787173485114),(-6533038352765983,-4305441243766195),(0,2719696793371278),(-4069326522502414,0)]
theorem cert34272 : fast b34272 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def r24_217 : Row := (FiveArea_0024[217]?).getD ⟨[],#[],.retained 0⟩
theorem cr24_217 : r24_217.cuts.toList = [b500] := by rfl
theorem ruler24_217 : ∀ b ∈ r24_217.cuts.toList, fast b := by
  intro b selected
  rw [cr24_217] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert500
def r25_163 : Row := (FiveArea_0025[163]?).getD ⟨[],#[],.retained 0⟩
theorem cr25_163 : r25_163.cuts.toList = [b513] := by rfl
theorem ruler25_163 : ∀ b ∈ r25_163.cuts.toList, fast b := by
  intro b selected
  rw [cr25_163] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert513
def r25_164 : Row := (FiveArea_0025[164]?).getD ⟨[],#[],.retained 0⟩
theorem cr25_164 : r25_164.cuts.toList = [b516] := by rfl
theorem ruler25_164 : ∀ b ∈ r25_164.cuts.toList, fast b := by
  intro b selected
  rw [cr25_164] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert516
def r25_165 : Row := (FiveArea_0025[165]?).getD ⟨[],#[],.retained 0⟩
theorem cr25_165 : r25_165.cuts.toList = [b514] := by rfl
theorem ruler25_165 : ∀ b ∈ r25_165.cuts.toList, fast b := by
  intro b selected
  rw [cr25_165] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert514
def r44_200 : Row := (FiveArea_0044[200]?).getD ⟨[],#[],.retained 0⟩
theorem cr44_200 : r44_200.cuts.toList = [b19152] := by rfl
theorem ruler44_200 : ∀ b ∈ r44_200.cuts.toList, fast b := by
  intro b selected
  rw [cr44_200] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert19152
def r44_202 : Row := (FiveArea_0044[202]?).getD ⟨[],#[],.retained 0⟩
theorem cr44_202 : r44_202.cuts.toList = [b19153] := by rfl
theorem ruler44_202 : ∀ b ∈ r44_202.cuts.toList, fast b := by
  intro b selected
  rw [cr44_202] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert19153
def r44_215 : Row := (FiveArea_0044[215]?).getD ⟨[],#[],.retained 0⟩
theorem cr44_215 : r44_215.cuts.toList = [b34272] := by rfl
theorem ruler44_215 : ∀ b ∈ r44_215.cuts.toList, fast b := by
  intro b selected
  rw [cr44_215] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert34272
def r48_20 : Row := (FiveArea_0048[20]?).getD ⟨[],#[],.retained 0⟩
theorem cr48_20 : r48_20.cuts.toList = [b17290] := by rfl
theorem ruler48_20 : ∀ b ∈ r48_20.cuts.toList, fast b := by
  intro b selected
  rw [cr48_20] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert17290
def r48_21 : Row := (FiveArea_0048[21]?).getD ⟨[],#[],.retained 0⟩
theorem cr48_21 : r48_21.cuts.toList = [b17289] := by rfl
theorem ruler48_21 : ∀ b ∈ r48_21.cuts.toList, fast b := by
  intro b selected
  rw [cr48_21] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert17289
def r48_22 : Row := (FiveArea_0048[22]?).getD ⟨[],#[],.retained 0⟩
theorem cr48_22 : r48_22.cuts.toList = [b17288] := by rfl
theorem ruler48_22 : ∀ b ∈ r48_22.cuts.toList, fast b := by
  intro b selected
  rw [cr48_22] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert17288
def r48_36 : Row := (FiveArea_0048[36]?).getD ⟨[],#[],.retained 0⟩
theorem cr48_36 : r48_36.cuts.toList = [b27830] := by rfl
theorem ruler48_36 : ∀ b ∈ r48_36.cuts.toList, fast b := by
  intro b selected
  rw [cr48_36] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert27830
def r48_38 : Row := (FiveArea_0048[38]?).getD ⟨[],#[],.retained 0⟩
theorem cr48_38 : r48_38.cuts.toList = [b27831] := by rfl
theorem ruler48_38 : ∀ b ∈ r48_38.cuts.toList, fast b := by
  intro b selected
  rw [cr48_38] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert27831
def actualRows : List Row := [r24_217,r25_163,r25_164,r25_165,r44_200,r44_202,r44_215,r48_20,r48_21,r48_22,r48_36,r48_38]
theorem signedRows : AllRows actualRows := by
  apply rows_of_fast
  intro r selected
  simp only [actualRows,List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ruler24_217
  · exact ruler25_163
  · exact ruler25_164
  · exact ruler25_165
  · exact ruler44_200
  · exact ruler44_202
  · exact ruler44_215
  · exact ruler48_20
  · exact ruler48_21
  · exact ruler48_22
  · exact ruler48_36
  · exact ruler48_38
#print axioms signedRows
end FastRows03
end FifthStrict.Endpoint
