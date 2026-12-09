import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0925
def c27696 : Cut := ⟨27696,[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f27696 : AnnotatedLeaf := [⟨⟨17894593968367456,[0, 9, 2, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47269649391138072,[8, 5, 10, 1, 11, 6, 4, 0, 9]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6893350678422407,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t27696 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done))) .done) .done)
def c27699 : Cut := ⟨27699,[(61310060517579817,66026219018932111),(141484755040568805,169781706048682566),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-5439393586742557),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f27699 : AnnotatedLeaf := [⟨⟨21005905194475611,[0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9418402112071515,[4, 0, 8, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨41633286731380809,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t27699 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (2,3) (.branch (0,3) .done (.branch (1,2) (.branch (2,1) .done .done) .done)) .done) .done) .done)
def c27734 : Cut := ⟨27734,[(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,10611356628042660),(-19037877553598949,-18357953355256130),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f27734 : AnnotatedLeaf := [⟨⟨29171757026868400,[4, 7, 0, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12026112252993410,[4, 7, 12, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30859724758066124,[4, 7, 12, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t27734 : CornerProof.Search := (.branch (1,1) (.branch (2,1) (.branch (2,0) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done) .done) .done)
def c27907 : Cut := ⟨27907,[(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(0,7074237752028440),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,11301783264886259),(0,2719696793371278),(0,4305441243766194)]⟩
def f27907 : AnnotatedLeaf := [⟨⟨36493859180842952,[0, 8, 3, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23817340240198832,[0, 9, 2, 3, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11746394616886151,[0, 9, 8, 10, 3, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t27907 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (1,3) .done .done))))) .done)
def c28260 : Cut := ⟨28260,[(63668139768255964,66026219018932111),(312150740808254927,313035020527258482),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f28260 : AnnotatedLeaf := [⟨⟨4400903648750799,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23420933689228057,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44235756699949079,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t28260 : CornerProof.Search := (.branch (0,3) (.branch (2,3) (.branch (2,0) .done (.branch (1,1) (.branch (0,0) (.branch (0,1) .done .done) .done) .done)) .done) .done)
def c28992 : Cut := ⟨28992,[(58951981266903670,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f28992 : AnnotatedLeaf := [⟨⟨21424494891943744,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32972767658425771,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17660331487558420,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t28992 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done))))
def c28994 : Cut := ⟨28994,[(61310060517579817,62489100142917890),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f28994 : AnnotatedLeaf := [⟨⟨24620429331510942,[0, 9, 2, 1, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23329337966797121,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24107826739619871,[0, 9, 5, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t28994 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))) .done))
def c29060 : Cut := ⟨29060,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f29060 : AnnotatedLeaf := [⟨⟨38182891202704616,[0, 2, 12, 3, 7, 10]⟩,(.cut 2 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1558667584456065,[11, 5, 3, 4]⟩,.terminal⟩,⟨⟨32316035250767254,[11, 2, 12, 3, 7]⟩,.terminal⟩]
def t29060 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (0,0) (.branch (0,3) (.branch (2,1) .done .done) .done) .done) .done)))
def cuts : List Cut := [c27696,c27699,c27734,c27907,c28260,c28992,c28994,c29060]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27696,t27696,c27696.box),(f27699,t27699,c27699.box),(f27734,t27734,c27734.box),(f27907,t27907,c27907.box),(f28260,t28260,c28260.box),(f28992,t28992,c28992.box),(f28994,t28994,c28994.box),(f29060,t29060,c29060.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27696 : FifthStrict.CornerKernel.rawCheck f27696 t27696 c27696.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27696 : StrictCut c27696 := physical c27696 f27696 t27696 check27696
theorem check27699 : FifthStrict.CornerKernel.rawCheck f27699 t27699 c27699.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27699 : StrictCut c27699 := physical c27699 f27699 t27699 check27699
theorem check27734 : FifthStrict.CornerKernel.rawCheck f27734 t27734 c27734.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27734 : StrictCut c27734 := physical c27734 f27734 t27734 check27734
theorem check27907 : FifthStrict.CornerKernel.rawCheck f27907 t27907 c27907.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27907 : StrictCut c27907 := physical c27907 f27907 t27907 check27907
theorem check28260 : FifthStrict.CornerKernel.rawCheck f28260 t28260 c28260.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28260 : StrictCut c28260 := physical c28260 f28260 t28260 check28260
theorem check28992 : FifthStrict.CornerKernel.rawCheck f28992 t28992 c28992.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28992 : StrictCut c28992 := physical c28992 f28992 t28992 check28992
theorem check28994 : FifthStrict.CornerKernel.rawCheck f28994 t28994 c28994.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28994 : StrictCut c28994 := physical c28994 f28994 t28994 check28994
theorem check29060 : FifthStrict.CornerKernel.rawCheck f29060 t29060 c29060.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29060 : StrictCut c29060 := physical c29060 f29060 t29060 check29060
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27696
  · exact area27699
  · exact area27734
  · exact area27907
  · exact area28260
  · exact area28992
  · exact area28994
  · exact area29060
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0925
