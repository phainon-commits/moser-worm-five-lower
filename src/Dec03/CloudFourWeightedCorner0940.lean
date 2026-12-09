import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0940
def c20755 : Cut := ⟨20755,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-5919981710178518,-5381801554707744),(-6119317785085377,-5439393586742557),(-6458161865649292,-5919981710178518),(-2039772595028460,0),(-2152720621883098,0)]⟩
def f20755 : AnnotatedLeaf := [⟨⟨21149725645842126,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨20630174252447152,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14827843792102858,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15449850347535798,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t20755 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) (.branch (0,3) .done .done) .done) .done))) .done)
def c20999 : Cut := ⟨20999,[(14148475504056880,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4733413632611599,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f20999 : AnnotatedLeaf := [⟨⟨1491156248141178,[9, 2, 10, 1, 6, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20692846437549408,[7, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8070058106590798,[7, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨41803533245646550,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20999 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (0,3) (.branch (0,0) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done) .done) .done)
def c21003 : Cut := ⟨21003,[(14148475504056880,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f21003 : AnnotatedLeaf := [⟨⟨1491156248141178,[9, 2, 10, 1, 6, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20692846437549408,[7, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8070058106590798,[7, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41803533245646550,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t21003 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))) .done) .done)
def c21096 : Cut := ⟨21096,[(66026219018932111,75458536021636699),(86659412462348393,88427971900355503),(0,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f21096 : AnnotatedLeaf := [⟨⟨17654226065269813,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8593017689181146,[0, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨16963717884694607,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28846632398782368,[0, 9, 8, 5, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩]
def t21096 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,3) (.branch (2,2) .done .done) .done))) .done))
def c21112 : Cut := ⟨21112,[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6288281764249234,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f21112 : AnnotatedLeaf := [⟨⟨15774372546374563,[11, 0, 2, 1, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10935452544860599,[5, 6, 1, 4, 11]⟩,.terminal⟩,⟨⟨7421016189771167,[5, 6, 12, 1, 7, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37926752756921606,[11, 2, 1, 4]⟩,.terminal⟩]
def t21112 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)))
def c21611 : Cut := ⟨21611,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f21611 : AnnotatedLeaf := [⟨⟨20449113046418885,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26797038027826891,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16982731183683788,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7828711779998370,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t21611 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done))))
def c21639 : Cut := ⟨21639,[(64847179393594037,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21639 : AnnotatedLeaf := [⟨⟨24424693380103008,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3538601878056367,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3753228448317285,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40341070331451274,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21639 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,0) (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done) .done) .done))
def c21759 : Cut := ⟨21759,[(0,9432317002704587),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,12663302136745684),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(0,4305441243766194)]⟩
def f21759 : AnnotatedLeaf := [⟨⟨8739901690454794,[0, 2, 3, 1, 5, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2767324199666693,[0, 7, 3, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2712152726275630,[0, 2, 10, 1, 5, 4, 6]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨57838215421530818,[0, 7, 1, 5, 4, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t21759 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done .done)) .done)) .done))
def cuts : List Cut := [c20755,c20999,c21003,c21096,c21112,c21611,c21639,c21759]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20755,t20755,c20755.box),(f20999,t20999,c20999.box),(f21003,t21003,c21003.box),(f21096,t21096,c21096.box),(f21112,t21112,c21112.box),(f21611,t21611,c21611.box),(f21639,t21639,c21639.box),(f21759,t21759,c21759.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20755 : FifthStrict.CornerKernel.rawCheck f20755 t20755 c20755.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20755 : StrictCut c20755 := physical c20755 f20755 t20755 check20755
theorem check20999 : FifthStrict.CornerKernel.rawCheck f20999 t20999 c20999.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20999 : StrictCut c20999 := physical c20999 f20999 t20999 check20999
theorem check21003 : FifthStrict.CornerKernel.rawCheck f21003 t21003 c21003.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21003 : StrictCut c21003 := physical c21003 f21003 t21003 check21003
theorem check21096 : FifthStrict.CornerKernel.rawCheck f21096 t21096 c21096.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21096 : StrictCut c21096 := physical c21096 f21096 t21096 check21096
theorem check21112 : FifthStrict.CornerKernel.rawCheck f21112 t21112 c21112.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21112 : StrictCut c21112 := physical c21112 f21112 t21112 check21112
theorem check21611 : FifthStrict.CornerKernel.rawCheck f21611 t21611 c21611.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21611 : StrictCut c21611 := physical c21611 f21611 t21611 check21611
theorem check21639 : FifthStrict.CornerKernel.rawCheck f21639 t21639 c21639.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21639 : StrictCut c21639 := physical c21639 f21639 t21639 check21639
theorem check21759 : FifthStrict.CornerKernel.rawCheck f21759 t21759 c21759.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21759 : StrictCut c21759 := physical c21759 f21759 t21759 check21759
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20755
  · exact area20999
  · exact area21003
  · exact area21096
  · exact area21112
  · exact area21611
  · exact area21639
  · exact area21759
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0940
