import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0543
def c25927 : Cut := ⟨25927,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-7534522176590841,-5381801554707744),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f25927 : AnnotatedLeaf := [⟨⟨39878618744146690,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8202550332690742,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1971394459900491,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨22005030501190012,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩]
def t25927 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (0,0) .done .done) .done))
def c26051 : Cut := ⟨26051,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26051 : AnnotatedLeaf := [⟨⟨15884434196083657,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32590802562754910,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7519382595372477,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16062974683716891,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩]
def t26051 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c26092 : Cut := ⟨26092,[(9432317002704587,14148475504056880),(367860363105478894,389083076361564214),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(0,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f26092 : AnnotatedLeaf := [⟨⟨4969430062347682,[0, 9, 2, 3, 1, 11, 4, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨37688904436371556,[2, 1, 11, 4, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨8853345546035158,[4, 0, 9, 6, 1, 11]⟩,.terminal⟩,⟨⟨20545913993173537,[0, 9, 6, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26092 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) (.branch (2,3) .done .done) .done))
def c26172 : Cut := ⟨26172,[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f26172 : AnnotatedLeaf := [⟨⟨23584011674282110,[4, 8, 9, 5, 1, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14850116794397709,[2, 1, 6, 7, 8, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨9270362802269178,[4, 12, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24353102766978937,[9, 5, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t26172 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
def c26196 : Cut := ⟨26196,[(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f26196 : AnnotatedLeaf := [⟨⟨25721093850566856,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨17391598293694705,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨24660336820041443,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4284565073624930,[2, 10, 11, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩]
def t26196 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def c26279 : Cut := ⟨26279,[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7451976599740692,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f26279 : AnnotatedLeaf := [⟨⟨27420531924056881,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2144533940307132,[0, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38654912360130494,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3837615813433427,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t26279 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)
def c26296 : Cut := ⟨26296,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8859492716178285),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f26296 : AnnotatedLeaf := [⟨⟨38704465181226191,[2, 10, 1, 7, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨14468798181719870,[0, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14402478245664806,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4481852429317067,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def t26296 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
def c26347 : Cut := ⟨26347,[(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,4305441243766194)]⟩
def f26347 : AnnotatedLeaf := [⟨⟨24504339143196288,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13348976837337504,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨29738161565463079,[2, 3, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4466116491931064,[2, 10, 1, 4, 9]⟩,.terminal⟩]
def t26347 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def cuts : List Cut := [c25927,c26051,c26092,c26172,c26196,c26279,c26296,c26347]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25927,t25927,c25927.box),(f26051,t26051,c26051.box),(f26092,t26092,c26092.box),(f26172,t26172,c26172.box),(f26196,t26196,c26196.box),(f26279,t26279,c26279.box),(f26296,t26296,c26296.box),(f26347,t26347,c26347.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25927 : FifthStrict.CornerKernel.rawCheck f25927 t25927 c25927.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25927 : StrictCut c25927 := physical c25927 f25927 t25927 check25927
theorem check26051 : FifthStrict.CornerKernel.rawCheck f26051 t26051 c26051.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26051 : StrictCut c26051 := physical c26051 f26051 t26051 check26051
theorem check26092 : FifthStrict.CornerKernel.rawCheck f26092 t26092 c26092.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26092 : StrictCut c26092 := physical c26092 f26092 t26092 check26092
theorem check26172 : FifthStrict.CornerKernel.rawCheck f26172 t26172 c26172.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26172 : StrictCut c26172 := physical c26172 f26172 t26172 check26172
theorem check26196 : FifthStrict.CornerKernel.rawCheck f26196 t26196 c26196.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26196 : StrictCut c26196 := physical c26196 f26196 t26196 check26196
theorem check26279 : FifthStrict.CornerKernel.rawCheck f26279 t26279 c26279.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26279 : StrictCut c26279 := physical c26279 f26279 t26279 check26279
theorem check26296 : FifthStrict.CornerKernel.rawCheck f26296 t26296 c26296.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26296 : StrictCut c26296 := physical c26296 f26296 t26296 check26296
theorem check26347 : FifthStrict.CornerKernel.rawCheck f26347 t26347 c26347.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26347 : StrictCut c26347 := physical c26347 f26347 t26347 check26347
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25927
  · exact area26051
  · exact area26092
  · exact area26172
  · exact area26196
  · exact area26279
  · exact area26296
  · exact area26347
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0543
