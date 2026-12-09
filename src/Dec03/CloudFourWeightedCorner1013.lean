import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1013
def c12655 : Cut := ⟨12655,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-8159090380113836,-1359848396685640),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f12655 : AnnotatedLeaf := [⟨⟨2194144296715942,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨4918551276112290,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3069395680874866,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨712623591531036,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6950346354858617,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12525091839803361,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27870779908842548,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1141171864239444,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7070283121538267,[2, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5605206103411560,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12655 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) (.branch (2,3) (.branch (1,0) .done (.branch (2,1) .done .done)) .done))
def c9668 : Cut := ⟨9668,[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,7958517471031995),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f9668 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t9668 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (0,3) (.branch (2,1) .done (.branch (2,0) .done (.branch (0,1) .done (.branch (2,3) .done .done)))) .done) .done) .done))
def c10259 : Cut := ⟨10259,[(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]⟩
def f10259 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 7, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t10259 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,0) (.branch (0,3) .done (.branch (2,0) .done (.branch (2,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done))) .done) .done))
def c12401 : Cut := ⟨12401,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12401 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12401 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,3) (.branch (2,0) (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done) .done)) .done))
def c26509 : Cut := ⟨26509,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f26509 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26509 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done))) .done)) .done)) .done)
def c6302 : Cut := ⟨6302,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6302 : AnnotatedLeaf := [⟨⟨24115665380872099,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47941928657055836,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6302 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,0) (.branch (0,3) (.branch (1,3) .done (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) .done .done)))) .done) .done) .done))
def c6366 : Cut := ⟨6366,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-283202197239745)]⟩
def f6366 : AnnotatedLeaf := [⟨⟨1746459762582071,[12, 0, 6, 2, 7, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨70311134275345864,[12, 0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t6366 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (1,0) (.branch (1,3) (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)) .done) .done)))
def c10492 : Cut := ⟨10492,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f10492 : AnnotatedLeaf := [⟨⟨50742698674458286,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨21314895363469649,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10492 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) (.branch (2,3) .done (.branch (0,1) (.branch (2,0) .done .done) .done)) .done) .done))))
def cuts : List Cut := [c12655,c9668,c10259,c12401,c26509,c6302,c6366,c10492]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12655,t12655,c12655.box),(f9668,t9668,c9668.box),(f10259,t10259,c10259.box),(f12401,t12401,c12401.box),(f26509,t26509,c26509.box),(f6302,t6302,c6302.box),(f6366,t6366,c6366.box),(f10492,t10492,c10492.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12655 : FifthStrict.CornerKernel.rawCheck f12655 t12655 c12655.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12655 : StrictCut c12655 := physical c12655 f12655 t12655 check12655
theorem check9668 : FifthStrict.CornerKernel.rawCheck f9668 t9668 c9668.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9668 : StrictCut c9668 := physical c9668 f9668 t9668 check9668
theorem check10259 : FifthStrict.CornerKernel.rawCheck f10259 t10259 c10259.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10259 : StrictCut c10259 := physical c10259 f10259 t10259 check10259
theorem check12401 : FifthStrict.CornerKernel.rawCheck f12401 t12401 c12401.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12401 : StrictCut c12401 := physical c12401 f12401 t12401 check12401
theorem check26509 : FifthStrict.CornerKernel.rawCheck f26509 t26509 c26509.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26509 : StrictCut c26509 := physical c26509 f26509 t26509 check26509
theorem check6302 : FifthStrict.CornerKernel.rawCheck f6302 t6302 c6302.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6302 : StrictCut c6302 := physical c6302 f6302 t6302 check6302
theorem check6366 : FifthStrict.CornerKernel.rawCheck f6366 t6366 c6366.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6366 : StrictCut c6366 := physical c6366 f6366 t6366 check6366
theorem check10492 : FifthStrict.CornerKernel.rawCheck f10492 t10492 c10492.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10492 : StrictCut c10492 := physical c10492 f10492 t10492 check10492
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12655
  · exact area9668
  · exact area10259
  · exact area12401
  · exact area26509
  · exact area6302
  · exact area6366
  · exact area10492
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1013
