import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0010
def c10273 : Cut := ⟨10273,[(68384298269608258,70742377520284405),(318340698841279812,320109258279286922),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]⟩
def f10273 : AnnotatedLeaf := [⟨⟨39108631902729287,[0, 6, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32948962135198648,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t10273 : CornerProof.Search := (.branch (0,1) .done .done)
def c10428 : Cut := ⟨10428,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f10428 : AnnotatedLeaf := [⟨⟨34144705162099227,[6, 2, 7, 1, 12, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37912888875828708,[6, 2, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t10428 : CornerProof.Search := (.branch (2,3) .done .done)
def c10614 : Cut := ⟨10614,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10267923243484222,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f10614 : AnnotatedLeaf := [⟨⟨27000849140307724,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨45056744897620211,[0, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t10614 : CornerProof.Search := (.branch (0,1) .done .done)
def c10686 : Cut := ⟨10686,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8370224534964517,-6458161865649292),(-16318180760227671,-10878787173485114),(-12010002048463975,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]⟩
def f10686 : AnnotatedLeaf := [⟨⟨44581563327522510,[8, 5, 1, 6, 10, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨27476030710405425,[2, 1, 6, 10, 11]⟩,.terminal⟩]
def t10686 : CornerProof.Search := (.branch (2,0) .done .done)
def c10769 : Cut := ⟨10769,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12768079643084354),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10769 : AnnotatedLeaf := [⟨⟨17250048877761356,[5, 9, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨54807545160166579,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10769 : CornerProof.Search := (.branch (1,1) .done .done)
def c10795 : Cut := ⟨10795,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(2719696793371278,3399620991714097),(-3767261088295421,-3632716049427728),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f10795 : AnnotatedLeaf := [⟨⟨46361508326111601,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25696085711816334,[0, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t10795 : CornerProof.Search := (.branch (1,1) .done .done)
def c10856 : Cut := ⟨10856,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10856 : AnnotatedLeaf := [⟨⟨20929245281906480,[2, 8, 1, 5, 10, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨51128348756021455,[0, 6, 7, 8, 3, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t10856 : CornerProof.Search := (.branch (2,1) .done .done)
def c11182 : Cut := ⟨11182,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-5439393586742557,0),(-7903024712500804,-4305441243766195)]⟩
def f11182 : AnnotatedLeaf := [⟨⟨35255712277463686,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨36801881760464249,[2, 8, 5, 1, 11, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t11182 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c10273,c10428,c10614,c10686,c10769,c10795,c10856,c11182]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10273,t10273,c10273.box),(f10428,t10428,c10428.box),(f10614,t10614,c10614.box),(f10686,t10686,c10686.box),(f10769,t10769,c10769.box),(f10795,t10795,c10795.box),(f10856,t10856,c10856.box),(f11182,t11182,c11182.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10273 : FifthStrict.CornerKernel.rawCheck f10273 t10273 c10273.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10273 : StrictCut c10273 := physical c10273 f10273 t10273 check10273
theorem check10428 : FifthStrict.CornerKernel.rawCheck f10428 t10428 c10428.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10428 : StrictCut c10428 := physical c10428 f10428 t10428 check10428
theorem check10614 : FifthStrict.CornerKernel.rawCheck f10614 t10614 c10614.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10614 : StrictCut c10614 := physical c10614 f10614 t10614 check10614
theorem check10686 : FifthStrict.CornerKernel.rawCheck f10686 t10686 c10686.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10686 : StrictCut c10686 := physical c10686 f10686 t10686 check10686
theorem check10769 : FifthStrict.CornerKernel.rawCheck f10769 t10769 c10769.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10769 : StrictCut c10769 := physical c10769 f10769 t10769 check10769
theorem check10795 : FifthStrict.CornerKernel.rawCheck f10795 t10795 c10795.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10795 : StrictCut c10795 := physical c10795 f10795 t10795 check10795
theorem check10856 : FifthStrict.CornerKernel.rawCheck f10856 t10856 c10856.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10856 : StrictCut c10856 := physical c10856 f10856 t10856 check10856
theorem check11182 : FifthStrict.CornerKernel.rawCheck f11182 t11182 c11182.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11182 : StrictCut c11182 := physical c11182 f11182 t11182 check11182
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10273
  · exact area10428
  · exact area10614
  · exact area10686
  · exact area10769
  · exact area10795
  · exact area10856
  · exact area11182
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0010
