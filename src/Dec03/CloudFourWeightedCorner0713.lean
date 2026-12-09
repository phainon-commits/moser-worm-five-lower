import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0713
def c25941 : Cut := ⟨25941,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f25941 : AnnotatedLeaf := [⟨⟨12341123614261728,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28168878067796497,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7564750113552218,[6, 2, 7, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23982842242317491,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25941 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) .done .done))))
def c26034 : Cut := ⟨26034,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(1768559438007110,7074237752028440),(-339962099171410,0),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-11839963420357035,-9687242798473938),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f26034 : AnnotatedLeaf := [⟨⟨34408746308335564,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14744339287619097,[0, 9, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12896337692901034,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10008170749072239,[2, 7, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t26034 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done))
def c26041 : Cut := ⟨26041,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,10611356628042660),(0,679924198342819),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26041 : AnnotatedLeaf := [⟨⟨8009335316210224,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17393851552051869,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨58644361138143,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨46595762808527698,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26041 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done)))
def c26108 : Cut := ⟨26108,[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(1359848396685639,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f26108 : AnnotatedLeaf := [⟨⟨1049020002438895,[2, 7, 10, 11, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨11623762535781575,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44825320044864389,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14559491454843075,[0, 6, 2, 7, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t26108 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done .done) .done)))
def c26117 : Cut := ⟨26117,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f26117 : AnnotatedLeaf := [⟨⟨40117843110881177,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6286514623813047,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9418983977143371,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16234252326090339,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26117 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done)
def c26226 : Cut := ⟨26226,[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f26226 : AnnotatedLeaf := [⟨⟨12979086616281558,[0, 8, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23621002535823086,[0, 8, 5, 10, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9942928578451200,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨25514576307372090,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t26226 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done))
def c26303 : Cut := ⟨26303,[(63668139768255964,66026219018932111),(148558992792597245,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-13598483966856393),(-14858976290434790,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f26303 : AnnotatedLeaf := [⟨⟨1302254887470147,[4, 0, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18579813481137739,[4, 7, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7262288874545924,[8, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨44913236794774124,[8, 5, 10, 1, 11, 6, 4, 0, 9]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26303 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (2,1) (.branch (1,1) .done .done) .done) .done) .done)
def c26618 : Cut := ⟨26618,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-9518938776799475,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f26618 : AnnotatedLeaf := [⟨⟨14766303033508912,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11666105174971435,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨33407619707411973,[2, 7, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12217566122035613,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t26618 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)))
def cuts : List Cut := [c25941,c26034,c26041,c26108,c26117,c26226,c26303,c26618]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25941,t25941,c25941.box),(f26034,t26034,c26034.box),(f26041,t26041,c26041.box),(f26108,t26108,c26108.box),(f26117,t26117,c26117.box),(f26226,t26226,c26226.box),(f26303,t26303,c26303.box),(f26618,t26618,c26618.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25941 : FifthStrict.CornerKernel.rawCheck f25941 t25941 c25941.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25941 : StrictCut c25941 := physical c25941 f25941 t25941 check25941
theorem check26034 : FifthStrict.CornerKernel.rawCheck f26034 t26034 c26034.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26034 : StrictCut c26034 := physical c26034 f26034 t26034 check26034
theorem check26041 : FifthStrict.CornerKernel.rawCheck f26041 t26041 c26041.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26041 : StrictCut c26041 := physical c26041 f26041 t26041 check26041
theorem check26108 : FifthStrict.CornerKernel.rawCheck f26108 t26108 c26108.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26108 : StrictCut c26108 := physical c26108 f26108 t26108 check26108
theorem check26117 : FifthStrict.CornerKernel.rawCheck f26117 t26117 c26117.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26117 : StrictCut c26117 := physical c26117 f26117 t26117 check26117
theorem check26226 : FifthStrict.CornerKernel.rawCheck f26226 t26226 c26226.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26226 : StrictCut c26226 := physical c26226 f26226 t26226 check26226
theorem check26303 : FifthStrict.CornerKernel.rawCheck f26303 t26303 c26303.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26303 : StrictCut c26303 := physical c26303 f26303 t26303 check26303
theorem check26618 : FifthStrict.CornerKernel.rawCheck f26618 t26618 c26618.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26618 : StrictCut c26618 := physical c26618 f26618 t26618 check26618
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25941
  · exact area26034
  · exact area26041
  · exact area26108
  · exact area26117
  · exact area26226
  · exact area26303
  · exact area26618
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0713
