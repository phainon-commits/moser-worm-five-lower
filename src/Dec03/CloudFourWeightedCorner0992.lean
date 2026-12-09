import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0992
def c27365 : Cut := ⟨27365,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,14148475504056880),(0,2719696793371278),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27365 : AnnotatedLeaf := [⟨⟨16885815970470921,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29697304909643574,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16770168215783660,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8704304942029779,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t27365 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,0) (.branch (0,3) .done .done) .done) (.branch (1,3) (.branch (0,0) .done .done) .done))) .done)
def c27479 : Cut := ⟨27479,[(14148475504056880,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f27479 : AnnotatedLeaf := [⟨⟨173740730942086,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨422257284467218,[4, 0, 2, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨43173200202951394,[4, 0, 2, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28288395819567236,[7, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27479 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) .done) (.branch (0,3) (.branch (0,0) .done (.branch (0,1) .done .done)) .done)) .done)
def c27922 : Cut := ⟨27922,[(9432317002704587,11790396253380733),(145021873916583025,162707468296654125),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,15069044353181679),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]⟩
def f27922 : AnnotatedLeaf := [⟨⟨22737722349546017,[0, 2, 3, 11, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36866781873686390,[0, 9, 8, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2426839887336767,[0, 8, 3, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10026249927358761,[0, 9, 2, 1, 3, 6, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t27922 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (0,1) .done (.branch (0,0) (.branch (0,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done) .done)) .done) .done)
def c28017 : Cut := ⟨28017,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-6799241983428197),(-3229080932824647,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f28017 : AnnotatedLeaf := [⟨⟨20160903947706527,[4, 12, 0, 6, 2, 10, 1, 8]⟩,(.rotate 5 .terminal)⟩,⟨⟨5337622755572712,[4, 12, 0, 6, 2, 10, 1]⟩,(.rotate 5 .terminal)⟩,⟨⟨18563788304569268,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27995279030079426,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t28017 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done))))
def c28133 : Cut := ⟨28133,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,10611356628042660),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28133 : AnnotatedLeaf := [⟨⟨2117073660172013,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26490318807196315,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20788455140238366,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22661746430321241,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28133 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done .done)) (.branch (1,1) .done (.branch (1,0) .done .done)))))
def c28179 : Cut := ⟨28179,[(14148475504056880,18864634005409174),(247598321320995409,254672559073023850),(0,14148475504056880),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f28179 : AnnotatedLeaf := [⟨⟨3806627016609468,[0, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14777054155888256,[0, 9, 7, 8, 1, 4, 12]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29490171824759442,[0, 9, 2, 8, 1, 4, 6]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23983741040670768,[2, 1, 5, 4, 12, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t28179 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (0,3) (.branch (1,0) (.branch (2,1) .done .done) .done) .done)))))
def c28259 : Cut := ⟨28259,[(63668139768255964,66026219018932111),(312150740808254927,313035020527258482),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f28259 : AnnotatedLeaf := [⟨⟨7447923864479216,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12425760242774387,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29788312425934378,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22395597504739953,[0, 9, 6, 7, 1, 3, 11, 5, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t28259 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,3) .done (.branch (0,1) (.branch (2,1) .done (.branch (2,0) .done (.branch (0,0) .done .done))) .done)) .done) .done)
def c28643 : Cut := ⟨28643,[(0,1179039625338073),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f28643 : AnnotatedLeaf := [⟨⟨16466280661196229,[9, 6, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨14912004987096775,[0, 2, 6, 1, 11, 7, 8, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨1927244699975858,[4, 12, 0, 2, 6, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨38752063689659073,[0, 2, 6, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t28643 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) (.branch (2,0) (.branch (1,1) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done) .done)))
def cuts : List Cut := [c27365,c27479,c27922,c28017,c28133,c28179,c28259,c28643]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27365,t27365,c27365.box),(f27479,t27479,c27479.box),(f27922,t27922,c27922.box),(f28017,t28017,c28017.box),(f28133,t28133,c28133.box),(f28179,t28179,c28179.box),(f28259,t28259,c28259.box),(f28643,t28643,c28643.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27365 : FifthStrict.CornerKernel.rawCheck f27365 t27365 c27365.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27365 : StrictCut c27365 := physical c27365 f27365 t27365 check27365
theorem check27479 : FifthStrict.CornerKernel.rawCheck f27479 t27479 c27479.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27479 : StrictCut c27479 := physical c27479 f27479 t27479 check27479
theorem check27922 : FifthStrict.CornerKernel.rawCheck f27922 t27922 c27922.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27922 : StrictCut c27922 := physical c27922 f27922 t27922 check27922
theorem check28017 : FifthStrict.CornerKernel.rawCheck f28017 t28017 c28017.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28017 : StrictCut c28017 := physical c28017 f28017 t28017 check28017
theorem check28133 : FifthStrict.CornerKernel.rawCheck f28133 t28133 c28133.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28133 : StrictCut c28133 := physical c28133 f28133 t28133 check28133
theorem check28179 : FifthStrict.CornerKernel.rawCheck f28179 t28179 c28179.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28179 : StrictCut c28179 := physical c28179 f28179 t28179 check28179
theorem check28259 : FifthStrict.CornerKernel.rawCheck f28259 t28259 c28259.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28259 : StrictCut c28259 := physical c28259 f28259 t28259 check28259
theorem check28643 : FifthStrict.CornerKernel.rawCheck f28643 t28643 c28643.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28643 : StrictCut c28643 := physical c28643 f28643 t28643 check28643
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27365
  · exact area27479
  · exact area27922
  · exact area28017
  · exact area28133
  · exact area28179
  · exact area28259
  · exact area28643
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0992
