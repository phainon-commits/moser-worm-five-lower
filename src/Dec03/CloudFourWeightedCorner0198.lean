import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0198
def c13010 : Cut := ⟨13010,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f13010 : AnnotatedLeaf := [⟨⟨2720574310751472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨8754875321813567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5258807023905155,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25084131982763213,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15231653410997745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15007551987696780,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13010 : CornerProof.Search := (.branch (2,3) .done .done)
def c13062 : Cut := ⟨13062,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f13062 : AnnotatedLeaf := [⟨⟨10833346368481449,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23398753160202837,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1091320189131082,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19217158019703975,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1054558133998426,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16462458166410163,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t13062 : CornerProof.Search := (.branch (2,1) .done .done)
def c13137 : Cut := ⟨13137,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f13137 : AnnotatedLeaf := [⟨⟨12146280324669859,[0, 9, 6, 2, 3, 11, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12376709773821641,[0, 6, 2, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨5954727161447665,[0, 6, 2, 7, 3, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨14444082715195237,[0, 9, 2, 7, 3, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23333119189044261,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3802674873749270,[0, 9, 6, 2, 7, 10, 3, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t13137 : CornerProof.Search := (.branch (0,0) .done .done)
def c13210 : Cut := ⟨13210,[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f13210 : AnnotatedLeaf := [⟨⟨9877022623150907,[0, 8, 5, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨9455301590454540,[0, 8, 2, 1, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6877927189642080,[0, 9, 5, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7237813222932062,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨24126522250634722,[0, 9, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨14483007161113622,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t13210 : CornerProof.Search := (.branch (0,0) .done .done)
def c13326 : Cut := ⟨13326,[(58951981266903670,60131020892241743),(325414936593308252,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f13326 : AnnotatedLeaf := [⟨⟨11808942626123,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨63571947648833,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨131701970466130,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25789472137516707,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5336431643543266,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40724607396126875,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t13326 : CornerProof.Search := (.branch (0,3) .done .done)
def c13446 : Cut := ⟨13446,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f13446 : AnnotatedLeaf := [⟨⟨20407370390872202,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14709446910915705,[4, 0, 9, 6, 2, 1, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4252398135585400,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2341465401402284,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21656682402274863,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8690230796877479,[4, 0, 9, 6, 2, 1, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t13446 : CornerProof.Search := (.branch (1,1) .done .done)
def c15408 : Cut := ⟨15408,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f15408 : AnnotatedLeaf := [⟨⟨17933215181447122,[0, 6, 2, 1, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4744060646533862,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4871479873898347,[0, 9, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18499690696771928,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21726141527414189,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4283006111862485,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t15408 : CornerProof.Search := (.branch (0,3) .done .done)
def c15419 : Cut := ⟨15419,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f15419 : AnnotatedLeaf := [⟨⟨3132649854470738,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15110215741461726,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6662199421688948,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16373470968105065,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨17245301201817677,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13533756850383779,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t15419 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c13010,c13062,c13137,c13210,c13326,c13446,c15408,c15419]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13010,t13010,c13010.box),(f13062,t13062,c13062.box),(f13137,t13137,c13137.box),(f13210,t13210,c13210.box),(f13326,t13326,c13326.box),(f13446,t13446,c13446.box),(f15408,t15408,c15408.box),(f15419,t15419,c15419.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13010 : FifthStrict.CornerKernel.rawCheck f13010 t13010 c13010.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13010 : StrictCut c13010 := physical c13010 f13010 t13010 check13010
theorem check13062 : FifthStrict.CornerKernel.rawCheck f13062 t13062 c13062.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13062 : StrictCut c13062 := physical c13062 f13062 t13062 check13062
theorem check13137 : FifthStrict.CornerKernel.rawCheck f13137 t13137 c13137.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13137 : StrictCut c13137 := physical c13137 f13137 t13137 check13137
theorem check13210 : FifthStrict.CornerKernel.rawCheck f13210 t13210 c13210.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13210 : StrictCut c13210 := physical c13210 f13210 t13210 check13210
theorem check13326 : FifthStrict.CornerKernel.rawCheck f13326 t13326 c13326.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13326 : StrictCut c13326 := physical c13326 f13326 t13326 check13326
theorem check13446 : FifthStrict.CornerKernel.rawCheck f13446 t13446 c13446.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13446 : StrictCut c13446 := physical c13446 f13446 t13446 check13446
theorem check15408 : FifthStrict.CornerKernel.rawCheck f15408 t15408 c15408.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15408 : StrictCut c15408 := physical c15408 f15408 t15408 check15408
theorem check15419 : FifthStrict.CornerKernel.rawCheck f15419 t15419 c15419.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15419 : StrictCut c15419 := physical c15419 f15419 t15419 check15419
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13010
  · exact area13062
  · exact area13137
  · exact area13210
  · exact area13326
  · exact area13446
  · exact area15408
  · exact area15419
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0198
