import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1004
def c10303 : Cut := ⟨10303,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-6458161865649292,0)]⟩
def f10303 : AnnotatedLeaf := [⟨⟨8581978537821091,[4, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4855033813778135,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25198353670805224,[4, 0, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15855460269837596,[2, 7, 1, 4, 9, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10241182032059582,[6, 2, 7, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7325585713626306,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t10303 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) (.branch (1,0) .done (.branch (1,3) (.branch (1,1) .done (.branch (2,0) (.branch (0,3) .done .done) .done)) .done)) .done))
def c10547 : Cut := ⟨10547,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,10611356628042660),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f10547 : AnnotatedLeaf := [⟨⟨23744521862083051,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2504061200621047,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨2851248019350681,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2512639296903292,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨31939341928142999,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8505781730826863,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t10547 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (2,1) (.branch (1,0) .done .done) (.branch (0,3) .done .done)) .done) (.branch (0,1) (.branch (0,0) .done .done) .done))
def c10561 : Cut := ⟨10561,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10561 : AnnotatedLeaf := [⟨⟨15846409115441441,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9146031693571176,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27361342069656150,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10441198565041356,[0, 9, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2794588199204524,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6468024395013286,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10561 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) .done) (.branch (2,3) (.branch (0,1) .done .done) .done))
def c11153 : Cut := ⟨11153,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f11153 : AnnotatedLeaf := [⟨⟨16750887748596043,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨14586646632799998,[9, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨1201607288874559,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨9964510466419395,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12963711458305191,[9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨16590230442932746,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩]
def t11153 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,3) (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done)) .done) .done)))
def c11449 : Cut := ⟨11449,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-9025900362121655),(-5439393586742557,0),(-6458161865649292,-472999017631885)]⟩
def f11449 : AnnotatedLeaf := [⟨⟨8030669255931176,[4, 6, 2, 10, 1, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11600642484845893,[0, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10420329728197721,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 1 6 true (.side 10 true) (.cut 2 4 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨2537463856087835,[0, 6, 2, 1, 12]⟩,.terminal⟩,⟨⟨14576701892199174,[2, 1, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨24891786820666134,[4, 6, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩]
def t11449 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,1) (.branch (1,0) .done .done) .done) (.branch (1,0) .done (.branch (2,0) .done .done)))))
def c12371 : Cut := ⟨12371,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12371 : AnnotatedLeaf := [⟨⟨2339314049874687,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21779197822134692,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23202401165024,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31391315678907694,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9940901238042943,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6583662847802893,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t12371 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (1,0) (.branch (0,1) (.branch (2,0) .done (.branch (2,3) .done (.branch (0,0) .done .done))) .done) .done) .done) .done)
def c13212 : Cut := ⟨13212,[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f13212 : AnnotatedLeaf := [⟨⟨18825008179826239,[0, 2, 10, 1, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1050965413362731,[0, 9, 5, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨12632431294365548,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨9556973477092468,[0, 9, 2, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18679449966372179,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨11312765706908768,[5, 1, 3, 4, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩]
def t13212 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (0,0) (.branch (0,3) (.branch (1,0) .done (.branch (1,3) .done .done)) (.branch (1,0) .done .done)) .done) .done))
def c15421 : Cut := ⟨15421,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f15421 : AnnotatedLeaf := [⟨⟨13632820058933810,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1017896454076469,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨20162620359596511,[6, 2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19788978099619010,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13781748334003429,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3673530731698704,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t15421 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (0,3) .done (.branch (2,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done)) .done) .done))
def cuts : List Cut := [c10303,c10547,c10561,c11153,c11449,c12371,c13212,c15421]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10303,t10303,c10303.box),(f10547,t10547,c10547.box),(f10561,t10561,c10561.box),(f11153,t11153,c11153.box),(f11449,t11449,c11449.box),(f12371,t12371,c12371.box),(f13212,t13212,c13212.box),(f15421,t15421,c15421.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10303 : FifthStrict.CornerKernel.rawCheck f10303 t10303 c10303.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10303 : StrictCut c10303 := physical c10303 f10303 t10303 check10303
theorem check10547 : FifthStrict.CornerKernel.rawCheck f10547 t10547 c10547.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10547 : StrictCut c10547 := physical c10547 f10547 t10547 check10547
theorem check10561 : FifthStrict.CornerKernel.rawCheck f10561 t10561 c10561.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10561 : StrictCut c10561 := physical c10561 f10561 t10561 check10561
theorem check11153 : FifthStrict.CornerKernel.rawCheck f11153 t11153 c11153.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11153 : StrictCut c11153 := physical c11153 f11153 t11153 check11153
theorem check11449 : FifthStrict.CornerKernel.rawCheck f11449 t11449 c11449.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11449 : StrictCut c11449 := physical c11449 f11449 t11449 check11449
theorem check12371 : FifthStrict.CornerKernel.rawCheck f12371 t12371 c12371.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12371 : StrictCut c12371 := physical c12371 f12371 t12371 check12371
theorem check13212 : FifthStrict.CornerKernel.rawCheck f13212 t13212 c13212.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13212 : StrictCut c13212 := physical c13212 f13212 t13212 check13212
theorem check15421 : FifthStrict.CornerKernel.rawCheck f15421 t15421 c15421.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15421 : StrictCut c15421 := physical c15421 f15421 t15421 check15421
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10303
  · exact area10547
  · exact area10561
  · exact area11153
  · exact area11449
  · exact area12371
  · exact area13212
  · exact area15421
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1004
