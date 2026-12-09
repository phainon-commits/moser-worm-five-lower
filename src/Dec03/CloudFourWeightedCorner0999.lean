import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0999
def c17431 : Cut := ⟨17431,[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f17431 : AnnotatedLeaf := [⟨⟨7962172532086317,[2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22289174613009846,[5, 0, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20958406104564095,[2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12068575925206573,[2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8779264863061102,[5, 12, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t17431 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (0,3) (.branch (0,1) (.branch (0,0) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done) .done)) .done)
def c17569 : Cut := ⟨17569,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-4960957103064568),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f17569 : AnnotatedLeaf := [⟨⟨12226465222681731,[2, 1, 12, 9, 6]⟩,.terminal⟩,⟨⟨3667504483051718,[9, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨9552634240837098,[9, 2, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8787549621657284,[9, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37823440469700103,[9, 2, 1, 4, 12]⟩,.terminal⟩]
def t17569 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (2,3) (.branch (1,2) (.branch (2,1) .done .done) .done) .done) .done))))
def c17598 : Cut := ⟨17598,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,14148475504056880),(-20397725950284588,-19717801751941769),(-7534522176590841,-6996342021120067),(-17678029156913310,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f17598 : AnnotatedLeaf := [⟨⟨4552244988529560,[4, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15130997887268421,[4, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9105245212702233,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32227592120133071,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11041513829294649,[4, 0, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t17598 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) (.branch (2,3) .done (.branch (2,1) .done .done)) (.branch (1,0) (.branch (2,0) .done .done) (.branch (2,0) .done .done))))
def c17647 : Cut := ⟨17647,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f17647 : AnnotatedLeaf := [⟨⟨17835815669997811,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨12569632537270374,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17344026409249648,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9403787256137341,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14904332165272760,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17647 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,3) (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done) .done)) .done)
def c18222 : Cut := ⟨18222,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f18222 : AnnotatedLeaf := [⟨⟨5835336519153291,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18191306171855778,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17064539916560036,[0, 9, 7, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19973061689552665,[0, 9, 7, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10993349740806163,[2, 10, 1, 6, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩]
def t18222 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done (.branch (0,3) (.branch (0,0) .done (.branch (1,0) .done (.branch (2,1) (.branch (0,1) .done .done) .done))) .done)))
def c18411 : Cut := ⟨18411,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f18411 : AnnotatedLeaf := [⟨⟨10613099799455385,[4, 0, 6, 2, 7, 10, 1, 3]⟩,.terminal⟩,⟨⟨5327019624725219,[4, 0, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1165949013205746,[2, 1, 8, 4, 12, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21358015204202698,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33593510396338886,[4, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t18411 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (2,0) (.branch (2,1) (.branch (0,3) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done) .done) .done) .done)
def c18412 : Cut := ⟨18412,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f18412 : AnnotatedLeaf := [⟨⟨10613099799455385,[4, 0, 6, 2, 7, 10, 1, 3]⟩,.terminal⟩,⟨⟨5327019624725219,[4, 0, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1165949013205746,[2, 1, 8, 4, 12, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21358015204202698,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33593510396338886,[4, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t18412 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (2,1) (.branch (2,0) (.branch (2,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done)) .done) .done) .done) .done)
def c18771 : Cut := ⟨18771,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f18771 : AnnotatedLeaf := [⟨⟨24037319993158147,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9770547944193386,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25913438751176304,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4009473687464133,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8326813661935962,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t18771 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) (.branch (0,0) (.branch (2,0) (.branch (0,3) (.branch (0,1) (.branch (2,3) .done .done) .done) .done) .done) .done) .done))
def cuts : List Cut := [c17431,c17569,c17598,c17647,c18222,c18411,c18412,c18771]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17431,t17431,c17431.box),(f17569,t17569,c17569.box),(f17598,t17598,c17598.box),(f17647,t17647,c17647.box),(f18222,t18222,c18222.box),(f18411,t18411,c18411.box),(f18412,t18412,c18412.box),(f18771,t18771,c18771.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17431 : FifthStrict.CornerKernel.rawCheck f17431 t17431 c17431.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17431 : StrictCut c17431 := physical c17431 f17431 t17431 check17431
theorem check17569 : FifthStrict.CornerKernel.rawCheck f17569 t17569 c17569.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17569 : StrictCut c17569 := physical c17569 f17569 t17569 check17569
theorem check17598 : FifthStrict.CornerKernel.rawCheck f17598 t17598 c17598.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17598 : StrictCut c17598 := physical c17598 f17598 t17598 check17598
theorem check17647 : FifthStrict.CornerKernel.rawCheck f17647 t17647 c17647.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17647 : StrictCut c17647 := physical c17647 f17647 t17647 check17647
theorem check18222 : FifthStrict.CornerKernel.rawCheck f18222 t18222 c18222.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18222 : StrictCut c18222 := physical c18222 f18222 t18222 check18222
theorem check18411 : FifthStrict.CornerKernel.rawCheck f18411 t18411 c18411.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18411 : StrictCut c18411 := physical c18411 f18411 t18411 check18411
theorem check18412 : FifthStrict.CornerKernel.rawCheck f18412 t18412 c18412.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18412 : StrictCut c18412 := physical c18412 f18412 t18412 check18412
theorem check18771 : FifthStrict.CornerKernel.rawCheck f18771 t18771 c18771.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18771 : StrictCut c18771 := physical c18771 f18771 t18771 check18771
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17431
  · exact area17569
  · exact area17598
  · exact area17647
  · exact area18222
  · exact area18411
  · exact area18412
  · exact area18771
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0999
