import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0507
def c33247 : Cut := ⟨33247,[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12813689938382541,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33247 : AnnotatedLeaf := [⟨⟨10119568258632767,[0, 9, 2, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8534150373254031,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨53403875406041136,[0, 9, 6, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33247 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)
def c33268 : Cut := ⟨33268,[(63668139768255964,66026219018932111),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33268 : AnnotatedLeaf := [⟨⟨15111782057381762,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨55480335547176113,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1465476433370059,[0, 9, 6, 7, 10, 11, 4]⟩,(.rotate 4 .terminal)⟩]
def t33268 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,3) .done .done)))
def c33279 : Cut := ⟨33279,[(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f33279 : AnnotatedLeaf := [⟨⟨28739009669496477,[0, 6, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15123966795472576,[0, 9, 2, 10, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨28194617572958881,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t33279 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (2,3) .done .done) .done) .done)
def c33374 : Cut := ⟨33374,[(70742377520284405,75458536021636699),(346637649849393573,360786125353450453),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-11488697781516884,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8795408294920654),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]⟩
def f33374 : AnnotatedLeaf := [⟨⟨17552377394244182,[9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26340707831990461,[4, 9, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28164508811693291,[2, 7, 10, 1, 4, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t33374 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done)))
def c33446 : Cut := ⟨33446,[(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33446 : AnnotatedLeaf := [⟨⟨28965781432083081,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2272657318897747,[2, 7, 1, 11, 3, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨40819155286947106,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33446 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (0,1) .done .done)) .done)
def c33550 : Cut := ⟨33550,[(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15254485292014228),(-21757574346970227,-10878787173485114),(2296159909726877,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f33550 : AnnotatedLeaf := [⟨⟨22682230075801468,[9, 0, 7, 1, 11, 8, 4, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3708164061351529,[9, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨45667199900774937,[9, 0, 7, 10, 1, 8, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t33550 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)
def c33638 : Cut := ⟨33638,[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(792871324477532,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13639379894064648),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]⟩
def f33638 : AnnotatedLeaf := [⟨⟨12288638172142318,[9, 2, 6, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3170131768063721,[0, 2, 6, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨56598824097721896,[9, 2, 6, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t33638 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) (.branch (0,1) .done .done))
def c33690 : Cut := ⟨33690,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33690 : AnnotatedLeaf := [⟨⟨44050883214669579,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8185467206526606,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨19821243616731749,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33690 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)
def cuts : List Cut := [c33247,c33268,c33279,c33374,c33446,c33550,c33638,c33690]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33247,t33247,c33247.box),(f33268,t33268,c33268.box),(f33279,t33279,c33279.box),(f33374,t33374,c33374.box),(f33446,t33446,c33446.box),(f33550,t33550,c33550.box),(f33638,t33638,c33638.box),(f33690,t33690,c33690.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33247 : FifthStrict.CornerKernel.rawCheck f33247 t33247 c33247.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33247 : StrictCut c33247 := physical c33247 f33247 t33247 check33247
theorem check33268 : FifthStrict.CornerKernel.rawCheck f33268 t33268 c33268.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33268 : StrictCut c33268 := physical c33268 f33268 t33268 check33268
theorem check33279 : FifthStrict.CornerKernel.rawCheck f33279 t33279 c33279.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33279 : StrictCut c33279 := physical c33279 f33279 t33279 check33279
theorem check33374 : FifthStrict.CornerKernel.rawCheck f33374 t33374 c33374.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33374 : StrictCut c33374 := physical c33374 f33374 t33374 check33374
theorem check33446 : FifthStrict.CornerKernel.rawCheck f33446 t33446 c33446.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33446 : StrictCut c33446 := physical c33446 f33446 t33446 check33446
theorem check33550 : FifthStrict.CornerKernel.rawCheck f33550 t33550 c33550.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33550 : StrictCut c33550 := physical c33550 f33550 t33550 check33550
theorem check33638 : FifthStrict.CornerKernel.rawCheck f33638 t33638 c33638.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33638 : StrictCut c33638 := physical c33638 f33638 t33638 check33638
theorem check33690 : FifthStrict.CornerKernel.rawCheck f33690 t33690 c33690.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33690 : StrictCut c33690 := physical c33690 f33690 t33690 check33690
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33247
  · exact area33268
  · exact area33279
  · exact area33374
  · exact area33446
  · exact area33550
  · exact area33638
  · exact area33690
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0507
