import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0494
def c26325 : Cut := ⟨26325,[(0,2358079250676146),(123799160660497704,127336279536511924),(0,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-1359848396685640),(2152720621883097,6458161865649291)]⟩
def f26325 : AnnotatedLeaf := [⟨⟨1641222456735845,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨41549316936184501,[7, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28867054645007589,[2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t26325 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done)
def c26343 : Cut := ⟨26343,[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(251104862551490,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f26343 : AnnotatedLeaf := [⟨⟨28473316242628850,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25194874560851531,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18389403234447553,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t26343 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (1,0) .done .done) .done))
def c26405 : Cut := ⟨26405,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,-879721621995506),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f26405 : AnnotatedLeaf := [⟨⟨48409767077565740,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11640226963803074,[0, 7, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12007599996559120,[0, 2, 1, 5, 4]⟩,.terminal⟩]
def t26405 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)
def c26432 : Cut := ⟨26432,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f26432 : AnnotatedLeaf := [⟨⟨2393730359625061,[0, 2, 3, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨4674692818366181,[0, 8, 3, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨64989170859936692,[0, 2, 3, 1, 4]⟩,.terminal⟩]
def t26432 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c26479 : Cut := ⟨26479,[(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,14148475504056880),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]⟩
def f26479 : AnnotatedLeaf := [⟨⟨5974901198108058,[0, 9, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨31213983381132234,[0, 9, 2, 5, 10, 1, 6, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨34868709458687643,[0, 2, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t26479 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def c26505 : Cut := ⟨26505,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26505 : AnnotatedLeaf := [⟨⟨28923547265406618,[0, 7, 2, 10, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15790596874342358,[0, 7, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27343449898178958,[0, 9, 7, 2, 1, 3, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t26505 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def c26605 : Cut := ⟨26605,[(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26605 : AnnotatedLeaf := [⟨⟨13979961193148824,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨8562610600883222,[4, 0, 9, 2, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩,⟨⟨49515022243895889,[2, 10, 1, 11, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩]
def t26605 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)
def c26671 : Cut := ⟨26671,[(61310060517579817,63668139768255964),(334257733783343802,337794852659358022),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]⟩
def f26671 : AnnotatedLeaf := [⟨⟨24937068702342483,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14679462665172613,[0, 9, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨32441062670412839,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t26671 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)
def cuts : List Cut := [c26325,c26343,c26405,c26432,c26479,c26505,c26605,c26671]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26325,t26325,c26325.box),(f26343,t26343,c26343.box),(f26405,t26405,c26405.box),(f26432,t26432,c26432.box),(f26479,t26479,c26479.box),(f26505,t26505,c26505.box),(f26605,t26605,c26605.box),(f26671,t26671,c26671.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26325 : FifthStrict.CornerKernel.rawCheck f26325 t26325 c26325.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26325 : StrictCut c26325 := physical c26325 f26325 t26325 check26325
theorem check26343 : FifthStrict.CornerKernel.rawCheck f26343 t26343 c26343.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26343 : StrictCut c26343 := physical c26343 f26343 t26343 check26343
theorem check26405 : FifthStrict.CornerKernel.rawCheck f26405 t26405 c26405.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26405 : StrictCut c26405 := physical c26405 f26405 t26405 check26405
theorem check26432 : FifthStrict.CornerKernel.rawCheck f26432 t26432 c26432.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26432 : StrictCut c26432 := physical c26432 f26432 t26432 check26432
theorem check26479 : FifthStrict.CornerKernel.rawCheck f26479 t26479 c26479.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26479 : StrictCut c26479 := physical c26479 f26479 t26479 check26479
theorem check26505 : FifthStrict.CornerKernel.rawCheck f26505 t26505 c26505.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26505 : StrictCut c26505 := physical c26505 f26505 t26505 check26505
theorem check26605 : FifthStrict.CornerKernel.rawCheck f26605 t26605 c26605.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26605 : StrictCut c26605 := physical c26605 f26605 t26605 check26605
theorem check26671 : FifthStrict.CornerKernel.rawCheck f26671 t26671 c26671.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26671 : StrictCut c26671 := physical c26671 f26671 t26671 check26671
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26325
  · exact area26343
  · exact area26405
  · exact area26432
  · exact area26479
  · exact area26505
  · exact area26605
  · exact area26671
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0494
