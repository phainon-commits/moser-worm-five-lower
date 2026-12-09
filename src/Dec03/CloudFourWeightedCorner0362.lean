import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0362
def c33048 : Cut := ⟨33048,[(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33048 : AnnotatedLeaf := [⟨⟨24732143534197268,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23513261660929606,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15352467551062339,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8459721291738721,[0, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33048 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done .done))
def c33119 : Cut := ⟨33119,[(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33119 : AnnotatedLeaf := [⟨⟨998305723639814,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29317787577851378,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8950763242687328,[0, 6, 2, 7, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32790737493749414,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33119 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c33165 : Cut := ⟨33165,[(61310060517579817,63668139768255964),(331604894626333137,332489174345336692),(0,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33165 : AnnotatedLeaf := [⟨⟨21303315852222942,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨3020828361159540,[0, 6, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34741313794156407,[0, 6, 2, 7, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12992136030389044,[0, 6, 2, 1, 5]⟩,.terminal⟩]
def t33165 : CornerProof.Search := (.branch (0,0) (.branch (0,3) .done .done) .done)
def c33215 : Cut := ⟨33215,[(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33215 : AnnotatedLeaf := [⟨⟨16335907809388036,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15044363561404142,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11606918148033405,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29070404519102351,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t33215 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
def c33257 : Cut := ⟨33257,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f33257 : AnnotatedLeaf := [⟨⟨28015450788912261,[0, 9, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4085253056309899,[0, 9, 7, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨150764518889252,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39806125673816522,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t33257 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c33263 : Cut := ⟨33263,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f33263 : AnnotatedLeaf := [⟨⟨18944691068777339,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12418104399220129,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40448868884028709,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨245929685901756,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33263 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
def c33283 : Cut := ⟨33283,[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33283 : AnnotatedLeaf := [⟨⟨33712329982200510,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30092318587321595,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4205071860742794,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4047873607663035,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t33283 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done .done) .done)
def c33286 : Cut := ⟨33286,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f33286 : AnnotatedLeaf := [⟨⟨33001460238794273,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15725009547911465,[0, 6, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15586008287423482,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7745115963798715,[0, 9, 7, 8, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33286 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c33048,c33119,c33165,c33215,c33257,c33263,c33283,c33286]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33048,t33048,c33048.box),(f33119,t33119,c33119.box),(f33165,t33165,c33165.box),(f33215,t33215,c33215.box),(f33257,t33257,c33257.box),(f33263,t33263,c33263.box),(f33283,t33283,c33283.box),(f33286,t33286,c33286.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33048 : FifthStrict.CornerKernel.rawCheck f33048 t33048 c33048.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33048 : StrictCut c33048 := physical c33048 f33048 t33048 check33048
theorem check33119 : FifthStrict.CornerKernel.rawCheck f33119 t33119 c33119.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33119 : StrictCut c33119 := physical c33119 f33119 t33119 check33119
theorem check33165 : FifthStrict.CornerKernel.rawCheck f33165 t33165 c33165.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33165 : StrictCut c33165 := physical c33165 f33165 t33165 check33165
theorem check33215 : FifthStrict.CornerKernel.rawCheck f33215 t33215 c33215.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33215 : StrictCut c33215 := physical c33215 f33215 t33215 check33215
theorem check33257 : FifthStrict.CornerKernel.rawCheck f33257 t33257 c33257.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33257 : StrictCut c33257 := physical c33257 f33257 t33257 check33257
theorem check33263 : FifthStrict.CornerKernel.rawCheck f33263 t33263 c33263.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33263 : StrictCut c33263 := physical c33263 f33263 t33263 check33263
theorem check33283 : FifthStrict.CornerKernel.rawCheck f33283 t33283 c33283.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33283 : StrictCut c33283 := physical c33283 f33283 t33283 check33283
theorem check33286 : FifthStrict.CornerKernel.rawCheck f33286 t33286 c33286.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33286 : StrictCut c33286 := physical c33286 f33286 t33286 check33286
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33048
  · exact area33119
  · exact area33165
  · exact area33215
  · exact area33257
  · exact area33263
  · exact area33283
  · exact area33286
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0362
