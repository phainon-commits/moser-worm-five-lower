import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0416
def c15970 : Cut := ⟨15970,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15970 : AnnotatedLeaf := [⟨⟨20287853287500292,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20913929584408907,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9616582257069216,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14163793878540039,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3912943601099194,[0, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3162491429310285,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15970 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c16021 : Cut := ⟨16021,[(64847179393594037,66026219018932111),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-5381801554707744),(10878787173485113,11558711371827932),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f16021 : AnnotatedLeaf := [⟨⟨14078611570208855,[0, 2, 7, 10, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17888387719850563,[0, 9, 2, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3306682566090257,[0, 6, 2, 7, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25833832449731118,[0, 9, 6, 2, 7, 10, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3350878803163044,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7599200928884095,[0, 9, 7, 8, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t16021 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c16041 : Cut := ⟨16041,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,0)]⟩
def f16041 : AnnotatedLeaf := [⟨⟨1269850299200915,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7302081095586301,[6, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨10466048768825641,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35939892791785536,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8830116132125715,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8249604950403825,[2, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t16041 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) .done)
def c16654 : Cut := ⟨16654,[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16654 : AnnotatedLeaf := [⟨⟨5628956718728275,[0, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6939161142777670,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3397699230297805,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20124489262147001,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13752130487373889,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22215157196603292,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t16654 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c16772 : Cut := ⟨16772,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f16772 : AnnotatedLeaf := [⟨⟨2064917869152047,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨14297909648589161,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7401947884293234,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨34037028380443875,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8886666148179812,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5369124107269803,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t16772 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c16874 : Cut := ⟨16874,[(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,7074237752028440),(-5779355685913967,-5439393586742557),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16874 : AnnotatedLeaf := [⟨⟨4039443445621350,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14199157295735657,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21381923481558918,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8861213019178347,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10350739756887952,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13225117038945709,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t16874 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) .done .done))
def c17117 : Cut := ⟨17117,[(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(0,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-17221764975064777,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f17117 : AnnotatedLeaf := [⟨⟨8724548514268419,[0, 9, 2, 1, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28451267195313996,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11134178958478702,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨3805702229447585,[0, 9, 8, 5, 10, 1, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5608674313075406,[0, 8, 5, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14333222827343825,[0, 9, 8, 5, 11, 7]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩]
def t17117 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done .done) .done)
def c17477 : Cut := ⟨17477,[(60131020892241743,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,9518938776799473),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-4305441243766195,0)]⟩
def f17477 : AnnotatedLeaf := [⟨⟨18297243877516053,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1064971608203854,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14388192899704381,[0, 9, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4549185855432274,[7, 10, 11, 5, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨25270727068079466,[7, 10, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨8487272728991905,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t17477 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c15970,c16021,c16041,c16654,c16772,c16874,c17117,c17477]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15970,t15970,c15970.box),(f16021,t16021,c16021.box),(f16041,t16041,c16041.box),(f16654,t16654,c16654.box),(f16772,t16772,c16772.box),(f16874,t16874,c16874.box),(f17117,t17117,c17117.box),(f17477,t17477,c17477.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15970 : FifthStrict.CornerKernel.rawCheck f15970 t15970 c15970.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15970 : StrictCut c15970 := physical c15970 f15970 t15970 check15970
theorem check16021 : FifthStrict.CornerKernel.rawCheck f16021 t16021 c16021.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16021 : StrictCut c16021 := physical c16021 f16021 t16021 check16021
theorem check16041 : FifthStrict.CornerKernel.rawCheck f16041 t16041 c16041.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16041 : StrictCut c16041 := physical c16041 f16041 t16041 check16041
theorem check16654 : FifthStrict.CornerKernel.rawCheck f16654 t16654 c16654.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16654 : StrictCut c16654 := physical c16654 f16654 t16654 check16654
theorem check16772 : FifthStrict.CornerKernel.rawCheck f16772 t16772 c16772.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16772 : StrictCut c16772 := physical c16772 f16772 t16772 check16772
theorem check16874 : FifthStrict.CornerKernel.rawCheck f16874 t16874 c16874.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16874 : StrictCut c16874 := physical c16874 f16874 t16874 check16874
theorem check17117 : FifthStrict.CornerKernel.rawCheck f17117 t17117 c17117.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17117 : StrictCut c17117 := physical c17117 f17117 t17117 check17117
theorem check17477 : FifthStrict.CornerKernel.rawCheck f17477 t17477 c17477.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17477 : StrictCut c17477 := physical c17477 f17477 t17477 check17477
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15970
  · exact area16021
  · exact area16041
  · exact area16654
  · exact area16772
  · exact area16874
  · exact area17117
  · exact area17477
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0416
