import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0400
def c29541 : Cut := ⟨29541,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-4759469388399738,-4419507289228328),(-2690900777353873,-2421810699618486),(-7479166181771017,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f29541 : AnnotatedLeaf := [⟨⟨15441394692555674,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨17766083212568483,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11889494153174042,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2339504065750165,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24621117913879569,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29541 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c29662 : Cut := ⟨29662,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f29662 : AnnotatedLeaf := [⟨⟨11804282085056520,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27910977121432198,[0, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨12124325528688007,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18164219145796168,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨2053790156955040,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def t29662 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done .done))
def c29698 : Cut := ⟨29698,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29698 : AnnotatedLeaf := [⟨⟨26683182660530767,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2767261146504586,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6055769130053815,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7846860501691850,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28704520599146916,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t29698 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c29725 : Cut := ⟨29725,[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,10878787173485113),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f29725 : AnnotatedLeaf := [⟨⟨5619833296203308,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19536130380040524,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6583898908480961,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨31423097041046092,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8894634412157048,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29725 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done .done))
def c29739 : Cut := ⟨29739,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f29739 : AnnotatedLeaf := [⟨⟨385156703987104,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1650937481038695,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21056899963544488,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16635149107246292,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32329450782111355,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t29739 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
def c29752 : Cut := ⟨29752,[(70742377520284405,73100456770960552),(318340698841279812,339563412097365133),(0,7074237752028440),(19037877553598947,21757574346970226),(-7534522176590841,-6458161865649292),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]⟩
def f29752 : AnnotatedLeaf := [⟨⟨1984064634890556,[0, 9, 6, 7, 11, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨828101074836209,[0, 6, 2, 10, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28625955267618640,[0, 2, 10, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38106916413739598,[0, 9, 2, 10, 11, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨2512556646842930,[0, 9, 2, 10, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29752 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done .done) .done)
def c29804 : Cut := ⟨29804,[(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f29804 : AnnotatedLeaf := [⟨⟨6569843779963643,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨271592205359167,[0, 6, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨3194186823544810,[0, 6, 2, 7, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49830980620632791,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12190990608427522,[0, 6, 2, 7, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t29804 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
def c29919 : Cut := ⟨29919,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f29919 : AnnotatedLeaf := [⟨⟨27482119964871720,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8028061940007239,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13910928086416378,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8972605709852681,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13663878336779916,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29919 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c29541,c29662,c29698,c29725,c29739,c29752,c29804,c29919]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29541,t29541,c29541.box),(f29662,t29662,c29662.box),(f29698,t29698,c29698.box),(f29725,t29725,c29725.box),(f29739,t29739,c29739.box),(f29752,t29752,c29752.box),(f29804,t29804,c29804.box),(f29919,t29919,c29919.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29541 : FifthStrict.CornerKernel.rawCheck f29541 t29541 c29541.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29541 : StrictCut c29541 := physical c29541 f29541 t29541 check29541
theorem check29662 : FifthStrict.CornerKernel.rawCheck f29662 t29662 c29662.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29662 : StrictCut c29662 := physical c29662 f29662 t29662 check29662
theorem check29698 : FifthStrict.CornerKernel.rawCheck f29698 t29698 c29698.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29698 : StrictCut c29698 := physical c29698 f29698 t29698 check29698
theorem check29725 : FifthStrict.CornerKernel.rawCheck f29725 t29725 c29725.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29725 : StrictCut c29725 := physical c29725 f29725 t29725 check29725
theorem check29739 : FifthStrict.CornerKernel.rawCheck f29739 t29739 c29739.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29739 : StrictCut c29739 := physical c29739 f29739 t29739 check29739
theorem check29752 : FifthStrict.CornerKernel.rawCheck f29752 t29752 c29752.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29752 : StrictCut c29752 := physical c29752 f29752 t29752 check29752
theorem check29804 : FifthStrict.CornerKernel.rawCheck f29804 t29804 c29804.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29804 : StrictCut c29804 := physical c29804 f29804 t29804 check29804
theorem check29919 : FifthStrict.CornerKernel.rawCheck f29919 t29919 c29919.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29919 : StrictCut c29919 := physical c29919 f29919 t29919 check29919
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29541
  · exact area29662
  · exact area29698
  · exact area29725
  · exact area29739
  · exact area29752
  · exact area29804
  · exact area29919
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0400
