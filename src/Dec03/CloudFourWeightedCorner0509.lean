import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0509
def c34374 : Cut := ⟨34374,[(4716158501352293,9432317002704587),(153864671106618575,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]⟩
def f34374 : AnnotatedLeaf := [⟨⟨49319355539835825,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9230896290824216,[0, 8, 3, 4, 7]⟩,.terminal⟩,⟨⟨13507342207267894,[8, 3, 5, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t34374 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)
def c34392 : Cut := ⟨34392,[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(1359848396685639,2039772595028458),(2152720621883097,4305441243766194)]⟩
def f34392 : AnnotatedLeaf := [⟨⟨27771232226434742,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨9114304725770245,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35172057085722947,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t34392 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,1) .done .done) .done))
def c34501 : Cut := ⟨34501,[(0,18864634005409174),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f34501 : AnnotatedLeaf := [⟨⟨40682866201965826,[0, 2, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨7162268185382341,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24212459650579767,[0, 2, 7, 3, 1, 11, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t34501 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c34689 : Cut := ⟨34689,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f34689 : AnnotatedLeaf := [⟨⟨22229458633622345,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19947476055522430,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29880659348783159,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t34689 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def c34700 : Cut := ⟨34700,[(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-7471992037636607,0)]⟩
def f34700 : AnnotatedLeaf := [⟨⟨48284417248596603,[0, 2, 3, 5]⟩,.terminal⟩,⟨⟨5255927818620182,[2, 7, 3, 5, 0]⟩,.terminal⟩,⟨⟨18517248970711150,[2, 7, 3, 4, 5, 0, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t34700 : CornerProof.Search := (.branch (0,0) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)
def c34846 : Cut := ⟨34846,[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-4419507289228328,-4079545190056918),(-2152720621883098,0)]⟩
def f34846 : AnnotatedLeaf := [⟨⟨48085486263469026,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13819890796428308,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10152216978030600,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t34846 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
def c35002 : Cut := ⟨35002,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2039772595028458),(0,2152720621883097)]⟩
def f35002 : AnnotatedLeaf := [⟨⟨29229004522317114,[0, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18351545381167579,[0, 2, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨24477044134443241,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t35002 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done)
def c35285 : Cut := ⟨35285,[(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,0),(0,8610882487532388)]⟩
def f35285 : AnnotatedLeaf := [⟨⟨13900379777487020,[0, 6, 7, 12, 1, 4, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4760874061123513,[0, 6, 7, 1, 9, 4, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨53396340199317401,[0, 2, 7, 12, 1, 9, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t35285 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def cuts : List Cut := [c34374,c34392,c34501,c34689,c34700,c34846,c35002,c35285]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34374,t34374,c34374.box),(f34392,t34392,c34392.box),(f34501,t34501,c34501.box),(f34689,t34689,c34689.box),(f34700,t34700,c34700.box),(f34846,t34846,c34846.box),(f35002,t35002,c35002.box),(f35285,t35285,c35285.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34374 : FifthStrict.CornerKernel.rawCheck f34374 t34374 c34374.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34374 : StrictCut c34374 := physical c34374 f34374 t34374 check34374
theorem check34392 : FifthStrict.CornerKernel.rawCheck f34392 t34392 c34392.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34392 : StrictCut c34392 := physical c34392 f34392 t34392 check34392
theorem check34501 : FifthStrict.CornerKernel.rawCheck f34501 t34501 c34501.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34501 : StrictCut c34501 := physical c34501 f34501 t34501 check34501
theorem check34689 : FifthStrict.CornerKernel.rawCheck f34689 t34689 c34689.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34689 : StrictCut c34689 := physical c34689 f34689 t34689 check34689
theorem check34700 : FifthStrict.CornerKernel.rawCheck f34700 t34700 c34700.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34700 : StrictCut c34700 := physical c34700 f34700 t34700 check34700
theorem check34846 : FifthStrict.CornerKernel.rawCheck f34846 t34846 c34846.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34846 : StrictCut c34846 := physical c34846 f34846 t34846 check34846
theorem check35002 : FifthStrict.CornerKernel.rawCheck f35002 t35002 c35002.box = true := check_of_batch batchCheckOK 6 rfl
theorem area35002 : StrictCut c35002 := physical c35002 f35002 t35002 check35002
theorem check35285 : FifthStrict.CornerKernel.rawCheck f35285 t35285 c35285.box = true := check_of_batch batchCheckOK 7 rfl
theorem area35285 : StrictCut c35285 := physical c35285 f35285 t35285 check35285
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34374
  · exact area34392
  · exact area34501
  · exact area34689
  · exact area34700
  · exact area34846
  · exact area35002
  · exact area35285
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0509
