import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0285
def c26198 : Cut := ⟨26198,[(61310060517579817,62489100142917890),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6753069098464558,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f26198 : AnnotatedLeaf := [⟨⟨39577493877714673,[0, 2, 10, 11, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨12890606303928852,[0, 2, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19589493856284410,[0, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t26198 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c26238 : Cut := ⟨26238,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-16504637711136153,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f26238 : AnnotatedLeaf := [⟨⟨23448717584279607,[0, 9, 5, 1, 7]⟩,.terminal⟩,⟨⟨12528218647506541,[0, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨36080657806141787,[0, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t26238 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c26246 : Cut := ⟨26246,[(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f26246 : AnnotatedLeaf := [⟨⟨5081874213431042,[0, 9, 2, 10, 11, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨32407911925757343,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34567807898739549,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t26246 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c26249 : Cut := ⟨26249,[(73100456770960552,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26249 : AnnotatedLeaf := [⟨⟨53488284392273105,[0, 5, 1, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5298422343552169,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13270887302102661,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t26249 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c26251 : Cut := ⟨26251,[(73100456770960552,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26251 : AnnotatedLeaf := [⟨⟨53488284392273105,[0, 5, 1, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5298422343552169,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13270887302102661,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t26251 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c26285 : Cut := ⟨26285,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f26285 : AnnotatedLeaf := [⟨⟨13959863897826081,[0, 8, 5, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨36193668757290419,[0, 9, 5, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21904061382811434,[0, 8, 5, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t26285 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c26291 : Cut := ⟨26291,[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(4863538454519552,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10614061984508574,-9687242798473938),(3399620991714097,3739583090885507),(-2152720621883098,-1614540466412324)]⟩
def f26291 : AnnotatedLeaf := [⟨⟨24956627439207386,[5, 10, 3, 4, 12, 0, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨41474787334325508,[0, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨5626179264395040,[0, 9, 5, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t26291 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c26370 : Cut := ⟨26370,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f26370 : AnnotatedLeaf := [⟨⟨25742307127569557,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24041456651479357,[0, 9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22273830258879020,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t26370 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c26198,c26238,c26246,c26249,c26251,c26285,c26291,c26370]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26198,t26198,c26198.box),(f26238,t26238,c26238.box),(f26246,t26246,c26246.box),(f26249,t26249,c26249.box),(f26251,t26251,c26251.box),(f26285,t26285,c26285.box),(f26291,t26291,c26291.box),(f26370,t26370,c26370.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26198 : FifthStrict.CornerKernel.rawCheck f26198 t26198 c26198.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26198 : StrictCut c26198 := physical c26198 f26198 t26198 check26198
theorem check26238 : FifthStrict.CornerKernel.rawCheck f26238 t26238 c26238.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26238 : StrictCut c26238 := physical c26238 f26238 t26238 check26238
theorem check26246 : FifthStrict.CornerKernel.rawCheck f26246 t26246 c26246.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26246 : StrictCut c26246 := physical c26246 f26246 t26246 check26246
theorem check26249 : FifthStrict.CornerKernel.rawCheck f26249 t26249 c26249.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26249 : StrictCut c26249 := physical c26249 f26249 t26249 check26249
theorem check26251 : FifthStrict.CornerKernel.rawCheck f26251 t26251 c26251.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26251 : StrictCut c26251 := physical c26251 f26251 t26251 check26251
theorem check26285 : FifthStrict.CornerKernel.rawCheck f26285 t26285 c26285.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26285 : StrictCut c26285 := physical c26285 f26285 t26285 check26285
theorem check26291 : FifthStrict.CornerKernel.rawCheck f26291 t26291 c26291.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26291 : StrictCut c26291 := physical c26291 f26291 t26291 check26291
theorem check26370 : FifthStrict.CornerKernel.rawCheck f26370 t26370 c26370.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26370 : StrictCut c26370 := physical c26370 f26370 t26370 check26370
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26198
  · exact area26238
  · exact area26246
  · exact area26249
  · exact area26251
  · exact area26285
  · exact area26291
  · exact area26370
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0285
