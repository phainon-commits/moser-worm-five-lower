import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0452
def c12838 : Cut := ⟨12838,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f12838 : AnnotatedLeaf := [⟨⟨16088638412116088,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨55968955625811847,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t12838 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)
def c12897 : Cut := ⟨12897,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-190798420949267)]⟩
def f12897 : AnnotatedLeaf := [⟨⟨22165445837613188,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨49892148200314747,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 4 .terminal)⟩]
def t12897 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,1) .done .done)) .done)
def c13055 : Cut := ⟨13055,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-6799241983428197,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f13055 : AnnotatedLeaf := [⟨⟨34729890359658386,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨37327703678269549,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t13055 : CornerProof.Search := (.branch (0,3) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)
def c13120 : Cut := ⟨13120,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f13120 : AnnotatedLeaf := [⟨⟨46527310400034675,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25530283637893260,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t13120 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done))
def c13203 : Cut := ⟨13203,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f13203 : AnnotatedLeaf := [⟨⟨37501299357448578,[7, 0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34556294680479357,[7, 9, 2, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t13203 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def c13241 : Cut := ⟨13241,[(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f13241 : AnnotatedLeaf := [⟨⟨58527332255551615,[8, 1, 11, 4, 12, 9]⟩,.terminal⟩,⟨⟨13530261782376320,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t13241 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c13324 : Cut := ⟨13324,[(0,9432317002704587),(113187804032455044,141484755040568805),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-5439393586742557),(4305441243766194,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f13324 : AnnotatedLeaf := [⟨⟨36006028692745427,[4, 11, 2, 3, 12, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨36051565345182508,[4, 11, 2, 12, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩]
def t13324 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done))
def c13429 : Cut := ⟨13429,[(56593902016227524,61310060517579817),(311266461089251372,339563412097365133),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-12916323731298583,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
def f13429 : AnnotatedLeaf := [⟨⟨70620076814270244,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1437517223657691,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t13429 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)
def cuts : List Cut := [c12838,c12897,c13055,c13120,c13203,c13241,c13324,c13429]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12838,t12838,c12838.box),(f12897,t12897,c12897.box),(f13055,t13055,c13055.box),(f13120,t13120,c13120.box),(f13203,t13203,c13203.box),(f13241,t13241,c13241.box),(f13324,t13324,c13324.box),(f13429,t13429,c13429.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12838 : FifthStrict.CornerKernel.rawCheck f12838 t12838 c12838.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12838 : StrictCut c12838 := physical c12838 f12838 t12838 check12838
theorem check12897 : FifthStrict.CornerKernel.rawCheck f12897 t12897 c12897.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12897 : StrictCut c12897 := physical c12897 f12897 t12897 check12897
theorem check13055 : FifthStrict.CornerKernel.rawCheck f13055 t13055 c13055.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13055 : StrictCut c13055 := physical c13055 f13055 t13055 check13055
theorem check13120 : FifthStrict.CornerKernel.rawCheck f13120 t13120 c13120.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13120 : StrictCut c13120 := physical c13120 f13120 t13120 check13120
theorem check13203 : FifthStrict.CornerKernel.rawCheck f13203 t13203 c13203.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13203 : StrictCut c13203 := physical c13203 f13203 t13203 check13203
theorem check13241 : FifthStrict.CornerKernel.rawCheck f13241 t13241 c13241.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13241 : StrictCut c13241 := physical c13241 f13241 t13241 check13241
theorem check13324 : FifthStrict.CornerKernel.rawCheck f13324 t13324 c13324.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13324 : StrictCut c13324 := physical c13324 f13324 t13324 check13324
theorem check13429 : FifthStrict.CornerKernel.rawCheck f13429 t13429 c13429.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13429 : StrictCut c13429 := physical c13429 f13429 t13429 check13429
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12838
  · exact area12897
  · exact area13055
  · exact area13120
  · exact area13203
  · exact area13241
  · exact area13324
  · exact area13429
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0452
