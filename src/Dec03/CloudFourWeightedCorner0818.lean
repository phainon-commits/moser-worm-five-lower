import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0818
def c19881 : Cut := ⟨19881,[(0,9432317002704587),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f19881 : AnnotatedLeaf := [⟨⟨16711855607808466,[0, 6, 10, 3, 4]⟩,.terminal⟩,⟨⟨32195947451250563,[0, 6, 3, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23149790978868905,[0, 9, 6, 10, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19881 : CornerProof.Search := (.branch (0,0) (.branch (0,1) (.branch (1,0) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done) .done)
def c20148 : Cut := ⟨20148,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f20148 : AnnotatedLeaf := [⟨⟨12595178094708691,[4, 12, 0, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨39655059914528830,[4, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19807356028690413,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩]
def t20148 : CornerProof.Search := (.branch (1,0) (.branch (0,3) (.branch (0,0) .done (.branch (2,3) .done (.branch (0,1) .done .done))) .done) .done)
def c20620 : Cut := ⟨20620,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-5439393586742557,-1359848396685640),(-4305441243766195,-656028909367924)]⟩
def f20620 : AnnotatedLeaf := [⟨⟨22090220735856540,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33534408037133037,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16432965264938357,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t20620 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)))
def c20648 : Cut := ⟨20648,[(71626657239287959,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f20648 : AnnotatedLeaf := [⟨⟨11654135964590066,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨3374383846223028,[6, 2, 10, 1, 8, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨57029074227114840,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t20648 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (1,3) (.branch (2,3) .done (.branch (2,1) .done .done)) .done) .done))
def c20719 : Cut := ⟨20719,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(1768559438007110,7074237752028440),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,0),(-3229080932824647,-42077311462507)]⟩
def f20719 : AnnotatedLeaf := [⟨⟨21277054894421384,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13969873057925920,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨36810666085580631,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20719 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (0,3) .done (.branch (1,1) (.branch (2,3) .done .done) .done)) .done) .done)
def c21117 : Cut := ⟨21117,[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6171678165577059,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5004573564735726),(-8159090380113836,-5439393586742557),(2152720621883097,3737960308831778)]⟩
def f21117 : AnnotatedLeaf := [⟨⟨8471061860003598,[5, 6, 1, 9, 10, 11]⟩,.terminal⟩,⟨⟨41569147834582086,[5, 6, 12, 1, 7, 4, 11]⟩,(.rotate 6 .terminal)⟩,⟨⟨22017384343342251,[2, 1, 9, 7, 4, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t21117 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (1,3) (.branch (1,1) .done .done) .done))) .done)
def c21150 : Cut := ⟨21150,[(61310060517579817,66026219018932111),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]⟩
def f21150 : AnnotatedLeaf := [⟨⟨23220154619766035,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42123532115561389,[0, 8, 2, 10, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨6713907302600511,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t21150 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (0,0) (.branch (2,0) (.branch (0,3) .done .done) .done) .done) .done))
def c21243 : Cut := ⟨21243,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f21243 : AnnotatedLeaf := [⟨⟨48400206956744119,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨13381617486284804,[4, 7, 0, 8, 3, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨10275769594899011,[4, 7, 0, 8, 5, 1, 6]⟩,(.rotate 6 .terminal)⟩]
def t21243 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) (.branch (1,2) (.branch (1,0) .done .done) .done) (.branch (1,0) .done .done)))
def cuts : List Cut := [c19881,c20148,c20620,c20648,c20719,c21117,c21150,c21243]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19881,t19881,c19881.box),(f20148,t20148,c20148.box),(f20620,t20620,c20620.box),(f20648,t20648,c20648.box),(f20719,t20719,c20719.box),(f21117,t21117,c21117.box),(f21150,t21150,c21150.box),(f21243,t21243,c21243.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19881 : FifthStrict.CornerKernel.rawCheck f19881 t19881 c19881.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19881 : StrictCut c19881 := physical c19881 f19881 t19881 check19881
theorem check20148 : FifthStrict.CornerKernel.rawCheck f20148 t20148 c20148.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20148 : StrictCut c20148 := physical c20148 f20148 t20148 check20148
theorem check20620 : FifthStrict.CornerKernel.rawCheck f20620 t20620 c20620.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20620 : StrictCut c20620 := physical c20620 f20620 t20620 check20620
theorem check20648 : FifthStrict.CornerKernel.rawCheck f20648 t20648 c20648.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20648 : StrictCut c20648 := physical c20648 f20648 t20648 check20648
theorem check20719 : FifthStrict.CornerKernel.rawCheck f20719 t20719 c20719.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20719 : StrictCut c20719 := physical c20719 f20719 t20719 check20719
theorem check21117 : FifthStrict.CornerKernel.rawCheck f21117 t21117 c21117.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21117 : StrictCut c21117 := physical c21117 f21117 t21117 check21117
theorem check21150 : FifthStrict.CornerKernel.rawCheck f21150 t21150 c21150.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21150 : StrictCut c21150 := physical c21150 f21150 t21150 check21150
theorem check21243 : FifthStrict.CornerKernel.rawCheck f21243 t21243 c21243.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21243 : StrictCut c21243 := physical c21243 f21243 t21243 check21243
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19881
  · exact area20148
  · exact area20620
  · exact area20648
  · exact area20719
  · exact area21117
  · exact area21150
  · exact area21243
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0818
