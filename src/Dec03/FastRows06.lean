import Dec03.FastScope
import Coverage.GlobalData.FiveArea_0110
import Coverage.GlobalData.FiveArea_0111
import Coverage.GlobalData.FiveArea_0128
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.Endpoint
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FastRows06
def b1083 : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9149062643003162,9687242798473936),(-19451781057496419,-16318180760227671),(11183999362823743,12916323731298582),(-7842855180327253,-5439393586742557),(1468792453255567,4305441243766194)]
theorem cert1083 : fast b1083 := .inr (.inr (.inr ⟨(2,4,1,9),by decide +kernel⟩))
def b6211 : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(2390593548441402,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16452290030795420),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
theorem cert6211 : fast b6211 := .inr (.inl (by decide +kernel))
def b6241 : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9149062643003162),(-19535865784555218,-16318180760227671),(10769650903283088,12916323731298582),(-7852363900436498,-5439393586742557),(1325987992815261,4305441243766194)]
theorem cert6241 : fast b6241 := .inr (.inr (.inr ⟨(2,4,1,9),by decide +kernel⟩))
def b7886 : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(6458161865649291,6996342021120065),(-19620516884303154,-16318180760227671),(9247204365506880,12310140662606395),(-7797693803839922,-5439393586742557),(884797358919538,4305441243766194)]
theorem cert7886 : fast b7886 := .inr (.inr (.inr ⟨(2,4,1,9),by decide +kernel⟩))
def b7887 : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(6996342021120065,7534522176590839),(-19596974947755023,-16318180760227671),(9629971422732591,12835799369961199),(-7809027742806148,-5439393586742557),(996445556849724,4305441243766194)]
theorem cert7887 : fast b7887 := .inr (.inr (.inr ⟨(2,4,1,9),by decide +kernel⟩))
def b7888 : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8072702332061613),(-19576399622353433,-16318180760227671),(10010960819113387,12916323731298582),(-7822346147912178,-5439393586742557),(1106936509819662,4305441243766194)]
theorem cert7888 : fast b7888 := .inr (.inr (.inr ⟨(2,4,1,9),by decide +kernel⟩))
def b7889 : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-19556838147299957,-16318180760227671),(10390715868908314,12916323731298582),(-7835877122920620,-5439393586742557),(1216776062139497,4305441243766194)]
theorem cert7889 : fast b7889 := .inr (.inr (.inr ⟨(2,4,1,9),by decide +kernel⟩))
def b7946 : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
theorem cert7946 : fast b7946 := .inr (.inr (.inr ⟨(5,7,0,3),by decide +kernel⟩))
def b7952 : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
theorem cert7952 : fast b7952 := .inr (.inr (.inr ⟨(5,7,0,3),by decide +kernel⟩))
def b10754 : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(8610882487532388,10822084332160728),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
theorem cert10754 : fast b10754 := .inr (.inr (.inr ⟨(0,1,2,5),by decide +kernel⟩))
def b11868 : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13454503886769356),(-21757574346970227,-16318180760227671),(13284375186669868,16595410103497612),(-8159090380113836,-5439393586742557),(1712064655335135,4305441243766194)]
theorem cert11868 : fast b11868 := .inr (.inr (.inr ⟨(2,4,1,9),by decide +kernel⟩))
def b11869 : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(13454503886769356,13963489908015665),(-21757574346970227,-16318180760227671),(13716918188705100,17066882941287774),(-8159090380113836,-5439393586742557),(1885595915025094,4305441243766194)]
theorem cert11869 : fast b11869 := .inr (.inr (.inr ⟨(2,4,1,9),by decide +kernel⟩))
def r110_133 : Row := (FiveArea_0110[133]?).getD ⟨[],#[],.retained 0⟩
theorem cr110_133 : r110_133.cuts.toList = [b10754] := by rfl
theorem ruler110_133 : ∀ b ∈ r110_133.cuts.toList, fast b := by
  intro b selected
  rw [cr110_133] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert10754
def r110_163 : Row := (FiveArea_0110[163]?).getD ⟨[],#[],.retained 0⟩
theorem cr110_163 : r110_163.cuts.toList = [b7889] := by rfl
theorem ruler110_163 : ∀ b ∈ r110_163.cuts.toList, fast b := by
  intro b selected
  rw [cr110_163] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert7889
def r110_164 : Row := (FiveArea_0110[164]?).getD ⟨[],#[],.retained 0⟩
theorem cr110_164 : r110_164.cuts.toList = [b7888] := by rfl
theorem ruler110_164 : ∀ b ∈ r110_164.cuts.toList, fast b := by
  intro b selected
  rw [cr110_164] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert7888
def r110_165 : Row := (FiveArea_0110[165]?).getD ⟨[],#[],.retained 0⟩
theorem cr110_165 : r110_165.cuts.toList = [b7887] := by rfl
theorem ruler110_165 : ∀ b ∈ r110_165.cuts.toList, fast b := by
  intro b selected
  rw [cr110_165] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert7887
def r110_166 : Row := (FiveArea_0110[166]?).getD ⟨[],#[],.retained 0⟩
theorem cr110_166 : r110_166.cuts.toList = [b7886] := by rfl
theorem ruler110_166 : ∀ b ∈ r110_166.cuts.toList, fast b := by
  intro b selected
  rw [cr110_166] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert7886
def r110_191 : Row := (FiveArea_0110[191]?).getD ⟨[],#[],.retained 0⟩
theorem cr110_191 : r110_191.cuts.toList = [b1083] := by rfl
theorem ruler110_191 : ∀ b ∈ r110_191.cuts.toList, fast b := by
  intro b selected
  rw [cr110_191] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert1083
def r110_192 : Row := (FiveArea_0110[192]?).getD ⟨[],#[],.retained 0⟩
theorem cr110_192 : r110_192.cuts.toList = [b6241] := by rfl
theorem ruler110_192 : ∀ b ∈ r110_192.cuts.toList, fast b := by
  intro b selected
  rw [cr110_192] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert6241
def r111_0 : Row := (FiveArea_0111[0]?).getD ⟨[],#[],.retained 0⟩
theorem cr111_0 : r111_0.cuts.toList = [b11869] := by rfl
theorem ruler111_0 : ∀ b ∈ r111_0.cuts.toList, fast b := by
  intro b selected
  rw [cr111_0] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert11869
def r111_1 : Row := (FiveArea_0111[1]?).getD ⟨[],#[],.retained 0⟩
theorem cr111_1 : r111_1.cuts.toList = [b11868] := by rfl
theorem ruler111_1 : ∀ b ∈ r111_1.cuts.toList, fast b := by
  intro b selected
  rw [cr111_1] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert11868
def r111_103 : Row := (FiveArea_0111[103]?).getD ⟨[],#[],.retained 0⟩
theorem cr111_103 : r111_103.cuts.toList = [b6211] := by rfl
theorem ruler111_103 : ∀ b ∈ r111_103.cuts.toList, fast b := by
  intro b selected
  rw [cr111_103] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert6211
def r128_155 : Row := (FiveArea_0128[155]?).getD ⟨[],#[],.retained 0⟩
theorem cr128_155 : r128_155.cuts.toList = [b7946] := by rfl
theorem ruler128_155 : ∀ b ∈ r128_155.cuts.toList, fast b := by
  intro b selected
  rw [cr128_155] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert7946
def r128_157 : Row := (FiveArea_0128[157]?).getD ⟨[],#[],.retained 0⟩
theorem cr128_157 : r128_157.cuts.toList = [b7952] := by rfl
theorem ruler128_157 : ∀ b ∈ r128_157.cuts.toList, fast b := by
  intro b selected
  rw [cr128_157] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert7952
def actualRows : List Row := [r110_133,r110_163,r110_164,r110_165,r110_166,r110_191,r110_192,r111_0,r111_1,r111_103,r128_155,r128_157]
theorem signedRows : AllRows actualRows := by
  apply rows_of_fast
  intro r selected
  simp only [actualRows,List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ruler110_133
  · exact ruler110_163
  · exact ruler110_164
  · exact ruler110_165
  · exact ruler110_166
  · exact ruler110_191
  · exact ruler110_192
  · exact ruler111_0
  · exact ruler111_1
  · exact ruler111_103
  · exact ruler128_155
  · exact ruler128_157
#print axioms signedRows
end FastRows06
end FifthStrict.Endpoint
