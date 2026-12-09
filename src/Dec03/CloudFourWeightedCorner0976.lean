import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0976
def c32432 : Cut := ⟨32432,[(9432317002704587,11790396253380733),(129104838974519034,134410517288540364),(7074237752028440,8842797190035550),(-679924198342820,0),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-1359848396685640,-679924198342820),(2690900777353871,3229080932824645)]⟩
def f32432 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t32432 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) (.branch (1,3) .done .done) .done) .done)) .done)) .done)
def c4035 : Cut := ⟨4035,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4035 : AnnotatedLeaf := [⟨⟨12762777501199854,[2, 7, 10, 11, 3, 5, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨59294816536728081,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4035 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (1,3) .done (.branch (0,3) (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done)) .done))
def c5170 : Cut := ⟨5170,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f5170 : AnnotatedLeaf := [⟨⟨18525669477035234,[0, 9, 2, 7, 3, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨53531924560892701,[0, 9, 6, 2, 7, 3, 11, 4]⟩,(.rotate 5 .terminal)⟩]
def t5170 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done)) .done))
def c6327 : Cut := ⟨6327,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6327 : AnnotatedLeaf := [⟨⟨40756269791177516,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31301324246750419,[0, 2, 10, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t6327 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,0) (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done .done))) .done) .done) .done))
def c6341 : Cut := ⟨6341,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f6341 : AnnotatedLeaf := [⟨⟨23632309813479518,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨48425284224448417,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t6341 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (2,3) (.branch (1,3) (.branch (2,1) .done .done) .done) .done) .done))))
def c6827 : Cut := ⟨6827,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-9518938776799475,-8839014578456656),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f6827 : AnnotatedLeaf := [⟨⟨27361960800854812,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44695633237073123,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6827 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,1) .done .done) .done))) .done) .done))
def c11301 : Cut := ⟨11301,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11301 : AnnotatedLeaf := [⟨⟨42167970436216081,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29889623601711854,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t11301 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (1,1) .done (.branch (1,3) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)) .done) .done))
def c12595 : Cut := ⟨12595,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,11419759560724858),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f12595 : AnnotatedLeaf := [⟨⟨57856256639684661,[7, 11, 0, 2, 12, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨14201337398243274,[7, 0, 2, 1, 9, 6, 4]⟩,(.cut 0 2 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t12595 : CornerProof.Search := (.branch (1,1) (.branch (0,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (0,3) .done .done))))) .done) .done)
def cuts : List Cut := [c32432,c4035,c5170,c6327,c6341,c6827,c11301,c12595]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32432,t32432,c32432.box),(f4035,t4035,c4035.box),(f5170,t5170,c5170.box),(f6327,t6327,c6327.box),(f6341,t6341,c6341.box),(f6827,t6827,c6827.box),(f11301,t11301,c11301.box),(f12595,t12595,c12595.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32432 : FifthStrict.CornerKernel.rawCheck f32432 t32432 c32432.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32432 : StrictCut c32432 := physical c32432 f32432 t32432 check32432
theorem check4035 : FifthStrict.CornerKernel.rawCheck f4035 t4035 c4035.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4035 : StrictCut c4035 := physical c4035 f4035 t4035 check4035
theorem check5170 : FifthStrict.CornerKernel.rawCheck f5170 t5170 c5170.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5170 : StrictCut c5170 := physical c5170 f5170 t5170 check5170
theorem check6327 : FifthStrict.CornerKernel.rawCheck f6327 t6327 c6327.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6327 : StrictCut c6327 := physical c6327 f6327 t6327 check6327
theorem check6341 : FifthStrict.CornerKernel.rawCheck f6341 t6341 c6341.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6341 : StrictCut c6341 := physical c6341 f6341 t6341 check6341
theorem check6827 : FifthStrict.CornerKernel.rawCheck f6827 t6827 c6827.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6827 : StrictCut c6827 := physical c6827 f6827 t6827 check6827
theorem check11301 : FifthStrict.CornerKernel.rawCheck f11301 t11301 c11301.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11301 : StrictCut c11301 := physical c11301 f11301 t11301 check11301
theorem check12595 : FifthStrict.CornerKernel.rawCheck f12595 t12595 c12595.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12595 : StrictCut c12595 := physical c12595 f12595 t12595 check12595
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32432
  · exact area4035
  · exact area5170
  · exact area6327
  · exact area6341
  · exact area6827
  · exact area11301
  · exact area12595
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0976
