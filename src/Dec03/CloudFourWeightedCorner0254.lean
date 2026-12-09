import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0254
def c34405 : Cut := ⟨34405,[(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f34405 : AnnotatedLeaf := [⟨⟨46440120855363971,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨25617473182563964,[0, 9, 2, 10, 1, 6, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t34405 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done .done))
def c34420 : Cut := ⟨34420,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,2719696793371278),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8041292426820482),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f34420 : AnnotatedLeaf := [⟨⟨16576298844291683,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨55481295193636252,[0, 8, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t34420 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c34433 : Cut := ⟨34433,[(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]⟩
def f34433 : AnnotatedLeaf := [⟨⟨42259384573510042,[0, 7, 2, 1, 4, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29798209464417893,[0, 7, 2, 1, 6]⟩,.terminal⟩]
def t34433 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) .done .done))
def c34467 : Cut := ⟨34467,[(66026219018932111,67205258644270184),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f34467 : AnnotatedLeaf := [⟨⟨34185797590366424,[0, 7, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37871796447561511,[0, 9, 7, 2, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t34467 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c34718 : Cut := ⟨34718,[(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f34718 : AnnotatedLeaf := [⟨⟨33451882924639596,[0, 6, 2, 10, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨38605711113288339,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t34718 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done .done) .done)
def c34845 : Cut := ⟨34845,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(219301370312881648,221069929750888758),(-17678029156913310,-16318180760227671),(-538180155470775,0),(-16318180760227671,-14958332363542032),(-2152720621883098,0),(-2719696793371279,-2379734694199870),(4305441243766194,4574531321501581)]⟩
def f34845 : AnnotatedLeaf := [⟨⟨43107176971184184,[4, 0, 6, 2, 12, 1, 9, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28950417066743751,[4, 0, 6, 2, 7, 12, 1, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t34845 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done .done) .done)
def c34874 : Cut := ⟨34874,[(63668139768255964,66026219018932111),(338679132378361577,339563412097365133),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-8072702332061615),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f34874 : AnnotatedLeaf := [⟨⟨39372741431622366,[0, 6, 2, 9, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32684852606305569,[11, 2, 7, 3, 1, 8, 5]⟩,.terminal⟩]
def t34874 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c34883 : Cut := ⟨34883,[(63668139768255964,66026219018932111),(346637649849393573,350174768725407793),(6189958033024885,7074237752028440),(-15638256561884852,-14958332363542032),(-12916323731298583,-11839963420357035),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]⟩
def f34883 : AnnotatedLeaf := [⟨⟨15863957357528682,[0, 9, 2, 1, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨56193636680399253,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 1 true) .terminal .terminal))⟩]
def t34883 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done .done))
def cuts : List Cut := [c34405,c34420,c34433,c34467,c34718,c34845,c34874,c34883]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34405,t34405,c34405.box),(f34420,t34420,c34420.box),(f34433,t34433,c34433.box),(f34467,t34467,c34467.box),(f34718,t34718,c34718.box),(f34845,t34845,c34845.box),(f34874,t34874,c34874.box),(f34883,t34883,c34883.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34405 : FifthStrict.CornerKernel.rawCheck f34405 t34405 c34405.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34405 : StrictCut c34405 := physical c34405 f34405 t34405 check34405
theorem check34420 : FifthStrict.CornerKernel.rawCheck f34420 t34420 c34420.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34420 : StrictCut c34420 := physical c34420 f34420 t34420 check34420
theorem check34433 : FifthStrict.CornerKernel.rawCheck f34433 t34433 c34433.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34433 : StrictCut c34433 := physical c34433 f34433 t34433 check34433
theorem check34467 : FifthStrict.CornerKernel.rawCheck f34467 t34467 c34467.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34467 : StrictCut c34467 := physical c34467 f34467 t34467 check34467
theorem check34718 : FifthStrict.CornerKernel.rawCheck f34718 t34718 c34718.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34718 : StrictCut c34718 := physical c34718 f34718 t34718 check34718
theorem check34845 : FifthStrict.CornerKernel.rawCheck f34845 t34845 c34845.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34845 : StrictCut c34845 := physical c34845 f34845 t34845 check34845
theorem check34874 : FifthStrict.CornerKernel.rawCheck f34874 t34874 c34874.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34874 : StrictCut c34874 := physical c34874 f34874 t34874 check34874
theorem check34883 : FifthStrict.CornerKernel.rawCheck f34883 t34883 c34883.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34883 : StrictCut c34883 := physical c34883 f34883 t34883 check34883
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34405
  · exact area34420
  · exact area34433
  · exact area34467
  · exact area34718
  · exact area34845
  · exact area34874
  · exact area34883
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0254
