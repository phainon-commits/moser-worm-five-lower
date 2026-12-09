import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0704
def c16214 : Cut := ⟨16214,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16214 : AnnotatedLeaf := [⟨⟨26758670412217682,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18498415637645427,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨26264429968784920,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨536078019279905,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t16214 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,0) .done .done))) .done)
def c16512 : Cut := ⟨16512,[(56593902016227524,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f16512 : AnnotatedLeaf := [⟨⟨1644440910817989,[2, 10, 3, 6, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14532118230552065,[2, 10, 1, 11, 6, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨3237158160007891,[8, 1, 11, 4, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨52643876736549989,[0, 9, 7, 8, 1, 11, 6]⟩,(.rotate 4 .terminal)⟩]
def t16512 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done)
def c16589 : Cut := ⟨16589,[(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16589 : AnnotatedLeaf := [⟨⟨25003377253297689,[0, 2, 10, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11281356954589140,[0, 2, 10, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25755313451235809,[7, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨10017546378805296,[0, 7, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t16589 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (1,0) .done (.branch (2,1) .done .done)) .done))
def c16694 : Cut := ⟨16694,[(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f16694 : AnnotatedLeaf := [⟨⟨22383646225981958,[11, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25096032053149763,[11, 0, 6, 2, 7, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14539597851799080,[11, 0, 2, 12, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10038317906997133,[11, 0, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t16694 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)))
def c16744 : Cut := ⟨16744,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-997014091266684)]⟩
def f16744 : AnnotatedLeaf := [⟨⟨51989717236757907,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6023121059174328,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1615943067480271,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨12428812674515428,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t16744 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done)) .done)
def c16992 : Cut := ⟨16992,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f16992 : AnnotatedLeaf := [⟨⟨22698498518807411,[0, 9, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2321454791365169,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11884627311215127,[0, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35153013416540228,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16992 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done)
def c16993 : Cut := ⟨16993,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f16993 : AnnotatedLeaf := [⟨⟨17088594542889747,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨43811166910740595,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2229286715464790,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8928545868832802,[0, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16993 : CornerProof.Search := (.branch (2,1) (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done)
def c17051 : Cut := ⟨17051,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f17051 : AnnotatedLeaf := [⟨⟨37373507304092540,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6663102237946848,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9011877377861122,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19009107118027424,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17051 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) .done .done))))
def cuts : List Cut := [c16214,c16512,c16589,c16694,c16744,c16992,c16993,c17051]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16214,t16214,c16214.box),(f16512,t16512,c16512.box),(f16589,t16589,c16589.box),(f16694,t16694,c16694.box),(f16744,t16744,c16744.box),(f16992,t16992,c16992.box),(f16993,t16993,c16993.box),(f17051,t17051,c17051.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16214 : FifthStrict.CornerKernel.rawCheck f16214 t16214 c16214.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16214 : StrictCut c16214 := physical c16214 f16214 t16214 check16214
theorem check16512 : FifthStrict.CornerKernel.rawCheck f16512 t16512 c16512.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16512 : StrictCut c16512 := physical c16512 f16512 t16512 check16512
theorem check16589 : FifthStrict.CornerKernel.rawCheck f16589 t16589 c16589.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16589 : StrictCut c16589 := physical c16589 f16589 t16589 check16589
theorem check16694 : FifthStrict.CornerKernel.rawCheck f16694 t16694 c16694.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16694 : StrictCut c16694 := physical c16694 f16694 t16694 check16694
theorem check16744 : FifthStrict.CornerKernel.rawCheck f16744 t16744 c16744.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16744 : StrictCut c16744 := physical c16744 f16744 t16744 check16744
theorem check16992 : FifthStrict.CornerKernel.rawCheck f16992 t16992 c16992.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16992 : StrictCut c16992 := physical c16992 f16992 t16992 check16992
theorem check16993 : FifthStrict.CornerKernel.rawCheck f16993 t16993 c16993.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16993 : StrictCut c16993 := physical c16993 f16993 t16993 check16993
theorem check17051 : FifthStrict.CornerKernel.rawCheck f17051 t17051 c17051.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17051 : StrictCut c17051 := physical c17051 f17051 t17051 check17051
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16214
  · exact area16512
  · exact area16589
  · exact area16694
  · exact area16744
  · exact area16992
  · exact area16993
  · exact area17051
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0704
