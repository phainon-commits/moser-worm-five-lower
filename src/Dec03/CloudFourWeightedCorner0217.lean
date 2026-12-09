import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0217
def c12624 : Cut := ⟨12624,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f12624 : AnnotatedLeaf := [⟨⟨4383146063506468,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15529780609460,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9017598102309387,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16717216476632106,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2294172561283311,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5596635290551519,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34033295763035682,[2, 7, 10, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t12624 : CornerProof.Search := (.branch (1,3) .done .done)
def c12650 : Cut := ⟨12650,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12650 : AnnotatedLeaf := [⟨⟨17444298243835290,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨3332896188718325,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1023070047259344,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4158131967035683,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10809144827502438,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24580132900587754,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10709919862989098,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12650 : CornerProof.Search := (.branch (1,3) .done .done)
def c12652 : Cut := ⟨12652,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12652 : AnnotatedLeaf := [⟨⟨17444298243835290,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨3332896188718325,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1023070047259344,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4158131967035683,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10809144827502438,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24580132900587754,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10709919862989098,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12652 : CornerProof.Search := (.branch (2,0) .done .done)
def c12695 : Cut := ⟨12695,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12695 : AnnotatedLeaf := [⟨⟨8192602485410827,[2, 10, 1, 8, 4, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨18262200449833357,[2, 1, 11, 8, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4860978843800627,[2, 10, 1, 4, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨103410789849142,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨8623697417605178,[2, 1, 5, 0, 6]⟩,.terminal⟩,⟨⟨5428196119431242,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨26586507931997560,[2, 7, 1, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def t12695 : CornerProof.Search := (.branch (1,1) .done .done)
def c12697 : Cut := ⟨12697,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12697 : AnnotatedLeaf := [⟨⟨8192602485410827,[2, 10, 1, 8, 4, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨18262200449833357,[2, 1, 11, 8, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4860978843800627,[2, 10, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨103410789849142,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8623697417605178,[2, 1, 5, 0, 6]⟩,.terminal⟩,⟨⟨5428196119431242,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨26586507931997560,[2, 7, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t12697 : CornerProof.Search := (.branch (1,0) .done .done)
def c12980 : Cut := ⟨12980,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7938157293193922),(-15298294462713442,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f12980 : AnnotatedLeaf := [⟨⟨4520007862108872,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10109397689522284,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨1855248354892862,[6, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨12796748981851441,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6577673924989619,[6, 2, 7, 1, 11, 3, 12, 0]⟩,.terminal⟩,⟨⟨29471895280722850,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6726621943840004,[0, 9, 6, 2, 1, 12]⟩,(.rotate 3 .terminal)⟩]
def t12980 : CornerProof.Search := (.branch (0,0) .done .done)
def c12981 : Cut := ⟨12981,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-7938157293193922,-7803612254326228),(-15298294462713442,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f12981 : AnnotatedLeaf := [⟨⟨4520007862108872,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10109397689522284,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨1855248354892862,[6, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨12796748981851441,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6577673924989619,[6, 2, 7, 1, 11, 3, 12, 0]⟩,.terminal⟩,⟨⟨29471895280722850,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6726621943840004,[0, 9, 6, 2, 1, 12]⟩,(.rotate 3 .terminal)⟩]
def t12981 : CornerProof.Search := (.branch (0,0) .done .done)
def c13382 : Cut := ⟨13382,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,10871296066008931),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f13382 : AnnotatedLeaf := [⟨⟨19913109555140327,[5, 0, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨1569114638554872,[9, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨63056159390709,[4, 0, 2, 7, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨11412618364925322,[2, 7, 10, 1, 11, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨18421888311049326,[4, 12, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12472543635703512,[2, 7, 1, 4, 6, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8205263373163864,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t13382 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c12624,c12650,c12652,c12695,c12697,c12980,c12981,c13382]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12624,t12624,c12624.box),(f12650,t12650,c12650.box),(f12652,t12652,c12652.box),(f12695,t12695,c12695.box),(f12697,t12697,c12697.box),(f12980,t12980,c12980.box),(f12981,t12981,c12981.box),(f13382,t13382,c13382.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12624 : FifthStrict.CornerKernel.rawCheck f12624 t12624 c12624.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12624 : StrictCut c12624 := physical c12624 f12624 t12624 check12624
theorem check12650 : FifthStrict.CornerKernel.rawCheck f12650 t12650 c12650.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12650 : StrictCut c12650 := physical c12650 f12650 t12650 check12650
theorem check12652 : FifthStrict.CornerKernel.rawCheck f12652 t12652 c12652.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12652 : StrictCut c12652 := physical c12652 f12652 t12652 check12652
theorem check12695 : FifthStrict.CornerKernel.rawCheck f12695 t12695 c12695.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12695 : StrictCut c12695 := physical c12695 f12695 t12695 check12695
theorem check12697 : FifthStrict.CornerKernel.rawCheck f12697 t12697 c12697.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12697 : StrictCut c12697 := physical c12697 f12697 t12697 check12697
theorem check12980 : FifthStrict.CornerKernel.rawCheck f12980 t12980 c12980.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12980 : StrictCut c12980 := physical c12980 f12980 t12980 check12980
theorem check12981 : FifthStrict.CornerKernel.rawCheck f12981 t12981 c12981.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12981 : StrictCut c12981 := physical c12981 f12981 t12981 check12981
theorem check13382 : FifthStrict.CornerKernel.rawCheck f13382 t13382 c13382.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13382 : StrictCut c13382 := physical c13382 f13382 t13382 check13382
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12624
  · exact area12650
  · exact area12652
  · exact area12695
  · exact area12697
  · exact area12980
  · exact area12981
  · exact area13382
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0217
