import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0671
def c10149 : Cut := ⟨10149,[(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f10149 : AnnotatedLeaf := [⟨⟨39922883435933813,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18731245109081830,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13403465492912292,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t10149 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)))
def c10150 : Cut := ⟨10150,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f10150 : AnnotatedLeaf := [⟨⟨39922883435933813,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18731245109081830,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13403465492912292,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t10150 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)))
def c10506 : Cut := ⟨10506,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f10506 : AnnotatedLeaf := [⟨⟨28907422245936358,[0, 6, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨37068996739547057,[6, 2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨6081175052444520,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 2 .terminal)⟩]
def t10506 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (1,3) .done .done)) .done))
def c10577 : Cut := ⟨10577,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-8334427042822415,-4305441243766195)]⟩
def f10577 : AnnotatedLeaf := [⟨⟨20097671607498394,[9, 8, 1, 11, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2660355491183599,[9, 8, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49299566939245941,[9, 2, 5, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩]
def t10577 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done)
def c10659 : Cut := ⟨10659,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10659 : AnnotatedLeaf := [⟨⟨24354912686276403,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 4 6 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46585033623475672,[9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1117647728175860,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t10659 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (1,0) .done (.branch (2,3) .done .done)) .done) .done)
def c10764 : Cut := ⟨10764,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10764 : AnnotatedLeaf := [⟨⟨1615675013230449,[5, 9, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32663764591122399,[5, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨37778154433575086,[4, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t10764 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) .done (.branch (0,0) .done (.branch (1,0) .done .done))))
def c10809 : Cut := ⟨10809,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f10809 : AnnotatedLeaf := [⟨⟨41609841928469441,[0, 9, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16413594021933141,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨14034158087525353,[2, 10, 1, 3, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t10809 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,0) (.branch (2,3) .done .done) .done) .done))
def c10855 : Cut := ⟨10855,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f10855 : AnnotatedLeaf := [⟨⟨23629227549894546,[0, 6, 7, 8, 3, 5, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18044990921318756,[0, 6, 7, 8, 1, 5, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30383375566714633,[0, 11, 2, 12, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t10855 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done (.branch (0,1) .done .done))) .done)
def cuts : List Cut := [c10149,c10150,c10506,c10577,c10659,c10764,c10809,c10855]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10149,t10149,c10149.box),(f10150,t10150,c10150.box),(f10506,t10506,c10506.box),(f10577,t10577,c10577.box),(f10659,t10659,c10659.box),(f10764,t10764,c10764.box),(f10809,t10809,c10809.box),(f10855,t10855,c10855.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10149 : FifthStrict.CornerKernel.rawCheck f10149 t10149 c10149.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10149 : StrictCut c10149 := physical c10149 f10149 t10149 check10149
theorem check10150 : FifthStrict.CornerKernel.rawCheck f10150 t10150 c10150.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10150 : StrictCut c10150 := physical c10150 f10150 t10150 check10150
theorem check10506 : FifthStrict.CornerKernel.rawCheck f10506 t10506 c10506.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10506 : StrictCut c10506 := physical c10506 f10506 t10506 check10506
theorem check10577 : FifthStrict.CornerKernel.rawCheck f10577 t10577 c10577.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10577 : StrictCut c10577 := physical c10577 f10577 t10577 check10577
theorem check10659 : FifthStrict.CornerKernel.rawCheck f10659 t10659 c10659.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10659 : StrictCut c10659 := physical c10659 f10659 t10659 check10659
theorem check10764 : FifthStrict.CornerKernel.rawCheck f10764 t10764 c10764.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10764 : StrictCut c10764 := physical c10764 f10764 t10764 check10764
theorem check10809 : FifthStrict.CornerKernel.rawCheck f10809 t10809 c10809.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10809 : StrictCut c10809 := physical c10809 f10809 t10809 check10809
theorem check10855 : FifthStrict.CornerKernel.rawCheck f10855 t10855 c10855.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10855 : StrictCut c10855 := physical c10855 f10855 t10855 check10855
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10149
  · exact area10150
  · exact area10506
  · exact area10577
  · exact area10659
  · exact area10764
  · exact area10809
  · exact area10855
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0671
