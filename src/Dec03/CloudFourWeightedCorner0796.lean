import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0796
def c6956 : Cut := ⟨6956,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6956 : AnnotatedLeaf := [⟨⟨30874584114820655,[0, 9, 7, 1, 3, 5, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨41183009923107280,[0, 6, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6956 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))) .done)
def c7307 : Cut := ⟨7307,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12235814695508153,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7307 : AnnotatedLeaf := [⟨⟨39969401008398531,[2, 7, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32088193029529404,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t7307 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (0,0) .done (.branch (1,3) (.branch (2,1) .done .done) .done))) .done)
def c7551 : Cut := ⟨7551,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(2294744169407015,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f7551 : AnnotatedLeaf := [⟨⟨58205017628613647,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13852576409314288,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t7551 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done))
def c8063 : Cut := ⟨8063,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8341792409797002),(-13598483966856393,-12918559768513574),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8063 : AnnotatedLeaf := [⟨⟨30099287853701756,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41958306184226179,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t8063 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (0,3) .done (.branch (1,1) .done .done)) .done)))
def c8244 : Cut := ⟨8244,[(0,9432317002704587),(130873398412526144,132641957850533254),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]⟩
def f8244 : AnnotatedLeaf := [⟨⟨10199078913737226,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨61858515124190709,[0, 8, 10, 3, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t8244 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,1) .done .done)) .done)))
def c8261 : Cut := ⟨8261,[(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f8261 : AnnotatedLeaf := [⟨⟨44992447906460168,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27065146131467767,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t8261 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (2,0) (.branch (1,3) (.branch (1,0) .done .done) .done) .done) .done) .done)
def c8309 : Cut := ⟨8309,[(61310060517579817,63668139768255964),(318340698841279812,325414936593308252),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f8309 : AnnotatedLeaf := [⟨⟨12967959842898191,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨59089634195029744,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t8309 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (0,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done))
def c9274 : Cut := ⟨9274,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(0,2719696793371278),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f9274 : AnnotatedLeaf := [⟨⟨50587124959836113,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨21470469078091822,[0, 9, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t9274 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (1,3) (.branch (2,3) .done .done) .done))) .done)
def cuts : List Cut := [c6956,c7307,c7551,c8063,c8244,c8261,c8309,c9274]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6956,t6956,c6956.box),(f7307,t7307,c7307.box),(f7551,t7551,c7551.box),(f8063,t8063,c8063.box),(f8244,t8244,c8244.box),(f8261,t8261,c8261.box),(f8309,t8309,c8309.box),(f9274,t9274,c9274.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6956 : FifthStrict.CornerKernel.rawCheck f6956 t6956 c6956.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6956 : StrictCut c6956 := physical c6956 f6956 t6956 check6956
theorem check7307 : FifthStrict.CornerKernel.rawCheck f7307 t7307 c7307.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7307 : StrictCut c7307 := physical c7307 f7307 t7307 check7307
theorem check7551 : FifthStrict.CornerKernel.rawCheck f7551 t7551 c7551.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7551 : StrictCut c7551 := physical c7551 f7551 t7551 check7551
theorem check8063 : FifthStrict.CornerKernel.rawCheck f8063 t8063 c8063.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8063 : StrictCut c8063 := physical c8063 f8063 t8063 check8063
theorem check8244 : FifthStrict.CornerKernel.rawCheck f8244 t8244 c8244.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8244 : StrictCut c8244 := physical c8244 f8244 t8244 check8244
theorem check8261 : FifthStrict.CornerKernel.rawCheck f8261 t8261 c8261.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8261 : StrictCut c8261 := physical c8261 f8261 t8261 check8261
theorem check8309 : FifthStrict.CornerKernel.rawCheck f8309 t8309 c8309.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8309 : StrictCut c8309 := physical c8309 f8309 t8309 check8309
theorem check9274 : FifthStrict.CornerKernel.rawCheck f9274 t9274 c9274.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9274 : StrictCut c9274 := physical c9274 f9274 t9274 check9274
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6956
  · exact area7307
  · exact area7551
  · exact area8063
  · exact area8244
  · exact area8261
  · exact area8309
  · exact area9274
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0796
