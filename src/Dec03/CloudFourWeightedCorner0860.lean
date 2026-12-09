import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0860
def c7094 : Cut := ⟨7094,[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7094 : AnnotatedLeaf := [⟨⟨1484250895362679,[2, 1, 11, 7, 8, 12, 5]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨436778258745626,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨22218499443984211,[2, 6, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨33480293038760637,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14437772401074781,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t7094 : CornerProof.Search := (.branch (1,0) (.branch (0,0) (.branch (1,1) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done) .done)
def c7302 : Cut := ⟨7302,[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f7302 : AnnotatedLeaf := [⟨⟨1525544292218354,[4, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10480089396716624,[9, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7330757921012411,[5, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36492950353973995,[5, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16228252074006549,[2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t7302 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (1,3) .done (.branch (0,0) .done (.branch (2,0) .done .done))) .done) .done)
def c7326 : Cut := ⟨7326,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-16652746331073591,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7326 : AnnotatedLeaf := [⟨⟨3011482202982445,[0, 2, 7, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨650045174701421,[0, 6, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨84668177397723,[0, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨14674639706288466,[0, 6, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨53636758776557879,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t7326 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))) .done)
def c7554 : Cut := ⟨7554,[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f7554 : AnnotatedLeaf := [⟨⟨336555657478060,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11429379321586514,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36237630230721830,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10314340872066009,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13739687956075521,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t7554 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)) .done)
def c7556 : Cut := ⟨7556,[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f7556 : AnnotatedLeaf := [⟨⟨3588122378695023,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3106240893503676,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17400223028631891,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34553016492296196,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13409991244801149,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t7556 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done))) .done)
def c7667 : Cut := ⟨7667,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f7667 : AnnotatedLeaf := [⟨⟨26960155235632996,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9417053616839635,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17774911835330286,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3341187990172477,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14564285359952539,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t7667 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (0,0) .done .done)))))
def c7702 : Cut := ⟨7702,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7702 : AnnotatedLeaf := [⟨⟨18594493990943868,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29471445713393647,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12810757122247602,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨708431137307344,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨10472466074035471,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩]
def t7702 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (2,0) .done .done) .done) .done)) .done)
def c8291 : Cut := ⟨8291,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8291 : AnnotatedLeaf := [⟨⟨8181003102641771,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4431743726970023,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5654975718412987,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨16073473691351498,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37716397798551654,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8291 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) (.branch (0,0) (.branch (2,1) .done .done) .done) .done)))
def cuts : List Cut := [c7094,c7302,c7326,c7554,c7556,c7667,c7702,c8291]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7094,t7094,c7094.box),(f7302,t7302,c7302.box),(f7326,t7326,c7326.box),(f7554,t7554,c7554.box),(f7556,t7556,c7556.box),(f7667,t7667,c7667.box),(f7702,t7702,c7702.box),(f8291,t8291,c8291.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7094 : FifthStrict.CornerKernel.rawCheck f7094 t7094 c7094.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7094 : StrictCut c7094 := physical c7094 f7094 t7094 check7094
theorem check7302 : FifthStrict.CornerKernel.rawCheck f7302 t7302 c7302.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7302 : StrictCut c7302 := physical c7302 f7302 t7302 check7302
theorem check7326 : FifthStrict.CornerKernel.rawCheck f7326 t7326 c7326.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7326 : StrictCut c7326 := physical c7326 f7326 t7326 check7326
theorem check7554 : FifthStrict.CornerKernel.rawCheck f7554 t7554 c7554.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7554 : StrictCut c7554 := physical c7554 f7554 t7554 check7554
theorem check7556 : FifthStrict.CornerKernel.rawCheck f7556 t7556 c7556.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7556 : StrictCut c7556 := physical c7556 f7556 t7556 check7556
theorem check7667 : FifthStrict.CornerKernel.rawCheck f7667 t7667 c7667.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7667 : StrictCut c7667 := physical c7667 f7667 t7667 check7667
theorem check7702 : FifthStrict.CornerKernel.rawCheck f7702 t7702 c7702.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7702 : StrictCut c7702 := physical c7702 f7702 t7702 check7702
theorem check8291 : FifthStrict.CornerKernel.rawCheck f8291 t8291 c8291.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8291 : StrictCut c8291 := physical c8291 f8291 t8291 check8291
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7094
  · exact area7302
  · exact area7326
  · exact area7554
  · exact area7556
  · exact area7667
  · exact area7702
  · exact area8291
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0860
