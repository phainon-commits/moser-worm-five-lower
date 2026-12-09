import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0854
def c31895 : Cut := ⟨31895,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31895 : AnnotatedLeaf := [⟨⟨44464520537814674,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨281653247198305,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6987280274266637,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨20324139978648317,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t31895 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)) .done)
def c32053 : Cut := ⟨32053,[(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]⟩
def f32053 : AnnotatedLeaf := [⟨⟨149511221154897,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11313414092453335,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14260956784947302,[0, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨46333711939372400,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32053 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) (.branch (0,1) (.branch (2,1) .done (.branch (2,0) .done .done)) .done) .done))
def c32275 : Cut := ⟨32275,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(6799241983428195,9518938776799473),(-12315478689172725,-9564374512576104),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f32275 : AnnotatedLeaf := [⟨⟨5210477202950383,[0, 2, 3, 7, 12]⟩,.terminal⟩,⟨⟨16610503503317577,[5, 3, 7, 12, 0]⟩,.terminal⟩,⟨⟨33814682246096645,[0, 8, 5, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16421931085563329,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t32275 : CornerProof.Search := (.branch (2,1) (.branch (0,0) (.branch (2,3) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done) .done)
def c32299 : Cut := ⟨32299,[(68384298269608258,70742377520284405),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-10238609493653652,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]⟩
def f32299 : AnnotatedLeaf := [⟨⟨5437999782139080,[0, 8, 5, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨35678194705955131,[0, 8, 5, 10, 1, 11, 3, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12794398620043511,[0, 5, 10, 1, 11, 3, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18147000929790212,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t32299 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done)) .done))
def c32364 : Cut := ⟨32364,[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f32364 : AnnotatedLeaf := [⟨⟨26682897888919129,[4, 0, 5, 1, 11, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1206385573252010,[4, 0, 5, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23234104921134338,[4, 9, 5, 1, 11, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20934205654622457,[2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t32364 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)) .done)
def c32410 : Cut := ⟨32410,[(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-4079545190056918,0),(2152720621883097,4305441243766194)]⟩
def f32410 : AnnotatedLeaf := [⟨⟨18662260194968867,[0, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18148092007732134,[0, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8580193302346822,[4, 12, 0, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨26667048532880110,[0, 9, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32410 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))) .done)
def c32428 : Cut := ⟨32428,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f32428 : AnnotatedLeaf := [⟨⟨26939466761650794,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17955379034464657,[4, 12, 9, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨25767719128565880,[2, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨1395029113246602,[2, 1, 11, 4, 7, 12, 9]⟩,.terminal⟩]
def t32428 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,3) (.branch (1,3) (.branch (2,0) .done .done) .done) .done) .done) .done)
def c32649 : Cut := ⟨32649,[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(8072702332061613,8610882487532388),(10878787173485113,11558711371827932),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]⟩
def f32649 : AnnotatedLeaf := [⟨⟨35021199791824539,[4, 12, 0, 2, 3, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨13015419004959622,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9572610705147250,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14448364535996523,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal)⟩]
def t32649 : CornerProof.Search := (.branch (0,3) (.branch (0,1) .done (.branch (1,1) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)) .done)
def cuts : List Cut := [c31895,c32053,c32275,c32299,c32364,c32410,c32428,c32649]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31895,t31895,c31895.box),(f32053,t32053,c32053.box),(f32275,t32275,c32275.box),(f32299,t32299,c32299.box),(f32364,t32364,c32364.box),(f32410,t32410,c32410.box),(f32428,t32428,c32428.box),(f32649,t32649,c32649.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31895 : FifthStrict.CornerKernel.rawCheck f31895 t31895 c31895.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31895 : StrictCut c31895 := physical c31895 f31895 t31895 check31895
theorem check32053 : FifthStrict.CornerKernel.rawCheck f32053 t32053 c32053.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32053 : StrictCut c32053 := physical c32053 f32053 t32053 check32053
theorem check32275 : FifthStrict.CornerKernel.rawCheck f32275 t32275 c32275.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32275 : StrictCut c32275 := physical c32275 f32275 t32275 check32275
theorem check32299 : FifthStrict.CornerKernel.rawCheck f32299 t32299 c32299.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32299 : StrictCut c32299 := physical c32299 f32299 t32299 check32299
theorem check32364 : FifthStrict.CornerKernel.rawCheck f32364 t32364 c32364.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32364 : StrictCut c32364 := physical c32364 f32364 t32364 check32364
theorem check32410 : FifthStrict.CornerKernel.rawCheck f32410 t32410 c32410.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32410 : StrictCut c32410 := physical c32410 f32410 t32410 check32410
theorem check32428 : FifthStrict.CornerKernel.rawCheck f32428 t32428 c32428.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32428 : StrictCut c32428 := physical c32428 f32428 t32428 check32428
theorem check32649 : FifthStrict.CornerKernel.rawCheck f32649 t32649 c32649.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32649 : StrictCut c32649 := physical c32649 f32649 t32649 check32649
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31895
  · exact area32053
  · exact area32275
  · exact area32299
  · exact area32364
  · exact area32410
  · exact area32428
  · exact area32649
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0854
