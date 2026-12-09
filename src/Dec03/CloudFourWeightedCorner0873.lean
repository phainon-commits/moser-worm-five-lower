import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0873
def c25784 : Cut := ⟨25784,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9687242798473938,-9149062643003164),(-13134893148990068,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-489122624873812)]⟩
def f25784 : AnnotatedLeaf := [⟨⟨8889460235670101,[6, 2, 10, 1, 8, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨5319478648074484,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21882330375834334,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10867222134947585,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨25099102643401430,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t25784 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) .done .done)))))
def c25808 : Cut := ⟨25808,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f25808 : AnnotatedLeaf := [⟨⟨9334934909258686,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37097795312540054,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14525279287302122,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2120617520466701,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8978967008360370,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩]
def t25808 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) .done .done))) .done))
def c25991 : Cut := ⟨25991,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,8842797190035550),(0,679924198342819),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f25991 : AnnotatedLeaf := [⟨⟨10722582162281573,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12761954387303159,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1912401700295173,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18886410040973026,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27774245747075002,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t25991 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (2,1) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done) .done)
def c26113 : Cut := ⟨26113,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f26113 : AnnotatedLeaf := [⟨⟨16792102059797749,[0, 9, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23316648215458126,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17476076129796654,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6368347917714479,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8104419715160926,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t26113 : CornerProof.Search := (.branch (0,0) (.branch (2,3) (.branch (1,3) .done .done) (.branch (1,0) .done .done)) (.branch (2,3) .done .done))
def c26286 : Cut := ⟨26286,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f26286 : AnnotatedLeaf := [⟨⟨16754032231389591,[0, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12668698326459099,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3038340088931354,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14686698559337412,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24909824831810478,[0, 9, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26286 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) .done))
def c26300 : Cut := ⟨26300,[(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10758559798408771,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f26300 : AnnotatedLeaf := [⟨⟨6181765868454398,[5, 10, 1, 3, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22879164200883065,[5, 10, 1, 3, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14810655764909647,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17131633895290255,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨11054374308390568,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26300 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (1,1) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done))
def c26302 : Cut := ⟨26302,[(63668139768255964,66026219018932111),(148558992792597245,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f26302 : AnnotatedLeaf := [⟨⟨33148260830228600,[4, 9, 8, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15795814868747617,[4, 7, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4590613135338966,[0, 7, 8, 10, 1, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18367808798493485,[0, 9, 8, 5, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨155096405119265,[4, 7, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t26302 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done))))
def c26506 : Cut := ⟨26506,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26506 : AnnotatedLeaf := [⟨⟨7861281532101849,[0, 7, 2, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11667695690578529,[0, 7, 8, 10, 11, 4]⟩,.terminal⟩,⟨⟨21538811670811531,[0, 9, 2, 1, 11, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨13936499295016877,[0, 9, 7, 8, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨17053305849419147,[0, 9, 7, 2, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26506 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)) .done)
def cuts : List Cut := [c25784,c25808,c25991,c26113,c26286,c26300,c26302,c26506]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25784,t25784,c25784.box),(f25808,t25808,c25808.box),(f25991,t25991,c25991.box),(f26113,t26113,c26113.box),(f26286,t26286,c26286.box),(f26300,t26300,c26300.box),(f26302,t26302,c26302.box),(f26506,t26506,c26506.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25784 : FifthStrict.CornerKernel.rawCheck f25784 t25784 c25784.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25784 : StrictCut c25784 := physical c25784 f25784 t25784 check25784
theorem check25808 : FifthStrict.CornerKernel.rawCheck f25808 t25808 c25808.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25808 : StrictCut c25808 := physical c25808 f25808 t25808 check25808
theorem check25991 : FifthStrict.CornerKernel.rawCheck f25991 t25991 c25991.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25991 : StrictCut c25991 := physical c25991 f25991 t25991 check25991
theorem check26113 : FifthStrict.CornerKernel.rawCheck f26113 t26113 c26113.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26113 : StrictCut c26113 := physical c26113 f26113 t26113 check26113
theorem check26286 : FifthStrict.CornerKernel.rawCheck f26286 t26286 c26286.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26286 : StrictCut c26286 := physical c26286 f26286 t26286 check26286
theorem check26300 : FifthStrict.CornerKernel.rawCheck f26300 t26300 c26300.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26300 : StrictCut c26300 := physical c26300 f26300 t26300 check26300
theorem check26302 : FifthStrict.CornerKernel.rawCheck f26302 t26302 c26302.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26302 : StrictCut c26302 := physical c26302 f26302 t26302 check26302
theorem check26506 : FifthStrict.CornerKernel.rawCheck f26506 t26506 c26506.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26506 : StrictCut c26506 := physical c26506 f26506 t26506 check26506
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25784
  · exact area25808
  · exact area25991
  · exact area26113
  · exact area26286
  · exact area26300
  · exact area26302
  · exact area26506
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0873
