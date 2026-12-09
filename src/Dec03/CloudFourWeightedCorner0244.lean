import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0244
def c21423 : Cut := ⟨21423,[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11123091240311305),(16318180760227669,21757574346970226),(8610882487532388,16768135759286227),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]⟩
def f21423 : AnnotatedLeaf := [⟨⟨32166323421420066,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39891270616507869,[0, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t21423 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c21428 : Cut := ⟨21428,[(0,4716158501352293),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11203745305317957),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]⟩
def f21428 : AnnotatedLeaf := [⟨⟨32166323421420066,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨39891270616507869,[0, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t21428 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c21702 : Cut := ⟨21702,[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f21702 : AnnotatedLeaf := [⟨⟨60686026451980456,[0, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨11371567585947479,[0, 2, 1, 3, 5]⟩,.terminal⟩]
def t21702 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done .done) .done)
def c21755 : Cut := ⟨21755,[(0,9432317002704587),(247598321320995409,254672559073023850),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(0,2152720621883097)]⟩
def f21755 : AnnotatedLeaf := [⟨⟨15117985943109834,[0, 7, 10, 1, 5, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨56939608094818101,[0, 7, 8, 10, 1, 5, 6]⟩,(.rotate 5 .terminal)⟩]
def t21755 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
def c25880 : Cut := ⟨25880,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f25880 : AnnotatedLeaf := [⟨⟨45923602581755284,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26133991456172651,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25880 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
def c25990 : Cut := ⟨25990,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-679924198342820,-339962099171410),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f25990 : AnnotatedLeaf := [⟨⟨39495397291732975,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨32562196746194960,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t25990 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c26214 : Cut := ⟨26214,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26214 : AnnotatedLeaf := [⟨⟨41581336808959165,[0, 9, 5, 10, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30476257228968770,[0, 8, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t26214 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c26220 : Cut := ⟨26220,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8228168032350325,-4305441243766195),(0,679924198342819),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26220 : AnnotatedLeaf := [⟨⟨34698138685248732,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨37359455352679203,[0, 8, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 4 true (.side 7 true) .terminal .terminal))⟩]
def t26220 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def cuts : List Cut := [c21423,c21428,c21702,c21755,c25880,c25990,c26214,c26220]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21423,t21423,c21423.box),(f21428,t21428,c21428.box),(f21702,t21702,c21702.box),(f21755,t21755,c21755.box),(f25880,t25880,c25880.box),(f25990,t25990,c25990.box),(f26214,t26214,c26214.box),(f26220,t26220,c26220.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21423 : FifthStrict.CornerKernel.rawCheck f21423 t21423 c21423.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21423 : StrictCut c21423 := physical c21423 f21423 t21423 check21423
theorem check21428 : FifthStrict.CornerKernel.rawCheck f21428 t21428 c21428.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21428 : StrictCut c21428 := physical c21428 f21428 t21428 check21428
theorem check21702 : FifthStrict.CornerKernel.rawCheck f21702 t21702 c21702.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21702 : StrictCut c21702 := physical c21702 f21702 t21702 check21702
theorem check21755 : FifthStrict.CornerKernel.rawCheck f21755 t21755 c21755.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21755 : StrictCut c21755 := physical c21755 f21755 t21755 check21755
theorem check25880 : FifthStrict.CornerKernel.rawCheck f25880 t25880 c25880.box = true := check_of_batch batchCheckOK 4 rfl
theorem area25880 : StrictCut c25880 := physical c25880 f25880 t25880 check25880
theorem check25990 : FifthStrict.CornerKernel.rawCheck f25990 t25990 c25990.box = true := check_of_batch batchCheckOK 5 rfl
theorem area25990 : StrictCut c25990 := physical c25990 f25990 t25990 check25990
theorem check26214 : FifthStrict.CornerKernel.rawCheck f26214 t26214 c26214.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26214 : StrictCut c26214 := physical c26214 f26214 t26214 check26214
theorem check26220 : FifthStrict.CornerKernel.rawCheck f26220 t26220 c26220.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26220 : StrictCut c26220 := physical c26220 f26220 t26220 check26220
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21423
  · exact area21428
  · exact area21702
  · exact area21755
  · exact area25880
  · exact area25990
  · exact area26214
  · exact area26220
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0244
