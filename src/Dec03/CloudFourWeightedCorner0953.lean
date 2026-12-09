import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0953
def c19361 : Cut := ⟨19361,[(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f19361 : AnnotatedLeaf := [⟨⟨12900044191423157,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨15684094469108204,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20218511039778495,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1113008515038862,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22141935822579215,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t19361 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done)) .done)
def c19516 : Cut := ⟨19516,[(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-14257023002512628,-6034442316004004),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f19516 : AnnotatedLeaf := [⟨⟨2964008065956872,[0, 6, 2, 10, 11, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨40910374251457256,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨22044572826494265,[0, 2, 10, 11, 1, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨3935012031906844,[0, 6, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2203626862112695,[0, 2, 10, 11, 1, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t19516 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done (.branch (1,2) (.branch (2,3) .done .done) .done))) .done))
def c19577 : Cut := ⟨19577,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-4305441243766195,-495993316465328)]⟩
def f19577 : AnnotatedLeaf := [⟨⟨12915720681294079,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨43900272178606392,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨8565104514212874,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4754895946949345,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1921600716865243,[0, 9, 6, 2, 1, 3, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t19577 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (1,1) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done)))))
def c19806 : Cut := ⟨19806,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,10611356628042660),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f19806 : AnnotatedLeaf := [⟨⟨3127982110776799,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12279781140913552,[0, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6143539963335624,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27240718134278475,[0, 9, 6, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23265572688623484,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t19806 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (0,1) (.branch (1,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done) .done))
def c19890 : Cut := ⟨19890,[(9432317002704587,14148475504056880),(374934600857507334,396157314113592655),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]⟩
def f19890 : AnnotatedLeaf := [⟨⟨9728775220139104,[0, 9, 6, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13371404632738025,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2431408701518150,[0, 9, 2, 10, 3, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5465344053836749,[0, 9, 2, 10, 3, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨41060661429695904,[0, 9, 2, 10, 3, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t19890 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) (.branch (1,3) (.branch (0,0) .done .done) (.branch (1,0) .done (.branch (0,0) .done .done))) .done))
def c19929 : Cut := ⟨19929,[(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f19929 : AnnotatedLeaf := [⟨⟨28555378572698001,[0, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2485664894377499,[9, 5, 10, 1, 4, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22928570467306600,[4, 0, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8373287046395435,[9, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9714693057150398,[4, 0, 2, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t19929 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (2,3) (.branch (2,1) (.branch (1,1) (.branch (1,3) .done .done) .done) .done) .done) .done) .done)
def c20048 : Cut := ⟨20048,[(63668139768255964,66026219018932111),(88427971900355503,90196531338362613),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f20048 : AnnotatedLeaf := [⟨⟨8548953957430777,[0, 8, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26289527700845924,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20148596582702443,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8791824726653960,[0, 9, 8, 5, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8278691070294829,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20048 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done (.branch (1,3) (.branch (0,1) .done (.branch (0,3) .done .done)) .done))) .done)
def c20316 : Cut := ⟨20316,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]⟩
def f20316 : AnnotatedLeaf := [⟨⟨31183143122355114,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1186716373282163,[0, 8, 10, 11, 4]⟩,.terminal⟩,⟨⟨1851267823191881,[0, 8, 5, 3, 6, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18807969532005594,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨19028497187093181,[0, 8, 3, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t20316 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done (.branch (0,3) (.branch (2,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done) .done)))
def cuts : List Cut := [c19361,c19516,c19577,c19806,c19890,c19929,c20048,c20316]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19361,t19361,c19361.box),(f19516,t19516,c19516.box),(f19577,t19577,c19577.box),(f19806,t19806,c19806.box),(f19890,t19890,c19890.box),(f19929,t19929,c19929.box),(f20048,t20048,c20048.box),(f20316,t20316,c20316.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19361 : FifthStrict.CornerKernel.rawCheck f19361 t19361 c19361.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19361 : StrictCut c19361 := physical c19361 f19361 t19361 check19361
theorem check19516 : FifthStrict.CornerKernel.rawCheck f19516 t19516 c19516.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19516 : StrictCut c19516 := physical c19516 f19516 t19516 check19516
theorem check19577 : FifthStrict.CornerKernel.rawCheck f19577 t19577 c19577.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19577 : StrictCut c19577 := physical c19577 f19577 t19577 check19577
theorem check19806 : FifthStrict.CornerKernel.rawCheck f19806 t19806 c19806.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19806 : StrictCut c19806 := physical c19806 f19806 t19806 check19806
theorem check19890 : FifthStrict.CornerKernel.rawCheck f19890 t19890 c19890.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19890 : StrictCut c19890 := physical c19890 f19890 t19890 check19890
theorem check19929 : FifthStrict.CornerKernel.rawCheck f19929 t19929 c19929.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19929 : StrictCut c19929 := physical c19929 f19929 t19929 check19929
theorem check20048 : FifthStrict.CornerKernel.rawCheck f20048 t20048 c20048.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20048 : StrictCut c20048 := physical c20048 f20048 t20048 check20048
theorem check20316 : FifthStrict.CornerKernel.rawCheck f20316 t20316 c20316.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20316 : StrictCut c20316 := physical c20316 f20316 t20316 check20316
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19361
  · exact area19516
  · exact area19577
  · exact area19806
  · exact area19890
  · exact area19929
  · exact area20048
  · exact area20316
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0953
