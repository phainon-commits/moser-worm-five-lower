import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0396
def c27775 : Cut := ⟨27775,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]⟩
def f27775 : AnnotatedLeaf := [⟨⟨27425290851160460,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1230756172131577,[9, 2, 5, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10475017417267572,[9, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨6524004780431824,[9, 2, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨26402524816936501,[9, 5, 1, 4, 7, 12]⟩,(.cut 2 4 true (.side 4 true) .terminal .terminal)⟩]
def t27775 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c27782 : Cut := ⟨27782,[(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]⟩
def f27782 : AnnotatedLeaf := [⟨⟨5810909138889622,[9, 8, 1, 11, 6, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5744449194929342,[9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11089863321972594,[9, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11174554485742816,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38237817896393561,[9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t27782 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) .done .done))
def c27783 : Cut := ⟨27783,[(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,8842797190035550),(-16318180760227671,-10878787173485114),(12916323731298582,13992684042240130),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f27783 : AnnotatedLeaf := [⟨⟨14773989099294270,[0, 8, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21221542351271368,[9, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12956021183646778,[4, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17786965701706491,[9, 2, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5319075702009026,[9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t27783 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c27810 : Cut := ⟨27810,[(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(3537118876014220,10611356628042660),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f27810 : AnnotatedLeaf := [⟨⟨3363159218626958,[4, 0, 2, 3, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨1381608889365167,[2, 3, 1, 11, 6, 4, 7, 12, 9]⟩,.terminal⟩,⟨⟨15130892755238719,[2, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28310802444952102,[8, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23871130729744987,[8, 3, 1, 11, 6, 4, 7, 12, 9]⟩,.terminal⟩]
def t27810 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done .done) .done)
def c27848 : Cut := ⟨27848,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-7616214591527580,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f27848 : AnnotatedLeaf := [⟨⟨2033660866026884,[0, 2, 10, 3, 6]⟩,.terminal⟩,⟨⟨57386141309580031,[0, 9, 8, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨66340256230242,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1032246362608906,[8, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨11539205243481870,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t27848 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done .done))
def c27862 : Cut := ⟨27862,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(2652839157010665,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-5381801554707744),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f27862 : AnnotatedLeaf := [⟨⟨6917799243618724,[0, 7, 8, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15949454269315436,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨11773570489959209,[0, 7, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22351326183654179,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15065443851380386,[0, 9, 7, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t27862 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c27924 : Cut := ⟨27924,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,8159090380113834),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f27924 : AnnotatedLeaf := [⟨⟨7798223715386476,[0, 8, 5, 3, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨14452075992044270,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨877352152130757,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨25385393254220744,[0, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23544548924145687,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t27924 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c27935 : Cut := ⟨27935,[(66026219018932111,70742377520284405),(205152894808824767,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]⟩
def f27935 : AnnotatedLeaf := [⟨⟨7508640818194673,[0, 2, 1, 11, 5, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13214304508729942,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11882447496937885,[0, 2, 1, 11, 6]⟩,.terminal⟩,⟨⟨14950576480436555,[0, 7, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24501624733628879,[0, 7, 8, 1, 11, 3, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t27935 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c27775,c27782,c27783,c27810,c27848,c27862,c27924,c27935]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27775,t27775,c27775.box),(f27782,t27782,c27782.box),(f27783,t27783,c27783.box),(f27810,t27810,c27810.box),(f27848,t27848,c27848.box),(f27862,t27862,c27862.box),(f27924,t27924,c27924.box),(f27935,t27935,c27935.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27775 : FifthStrict.CornerKernel.rawCheck f27775 t27775 c27775.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27775 : StrictCut c27775 := physical c27775 f27775 t27775 check27775
theorem check27782 : FifthStrict.CornerKernel.rawCheck f27782 t27782 c27782.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27782 : StrictCut c27782 := physical c27782 f27782 t27782 check27782
theorem check27783 : FifthStrict.CornerKernel.rawCheck f27783 t27783 c27783.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27783 : StrictCut c27783 := physical c27783 f27783 t27783 check27783
theorem check27810 : FifthStrict.CornerKernel.rawCheck f27810 t27810 c27810.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27810 : StrictCut c27810 := physical c27810 f27810 t27810 check27810
theorem check27848 : FifthStrict.CornerKernel.rawCheck f27848 t27848 c27848.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27848 : StrictCut c27848 := physical c27848 f27848 t27848 check27848
theorem check27862 : FifthStrict.CornerKernel.rawCheck f27862 t27862 c27862.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27862 : StrictCut c27862 := physical c27862 f27862 t27862 check27862
theorem check27924 : FifthStrict.CornerKernel.rawCheck f27924 t27924 c27924.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27924 : StrictCut c27924 := physical c27924 f27924 t27924 check27924
theorem check27935 : FifthStrict.CornerKernel.rawCheck f27935 t27935 c27935.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27935 : StrictCut c27935 := physical c27935 f27935 t27935 check27935
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27775
  · exact area27782
  · exact area27783
  · exact area27810
  · exact area27848
  · exact area27862
  · exact area27924
  · exact area27935
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0396
