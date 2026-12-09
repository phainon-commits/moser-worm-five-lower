import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0359
def c31485 : Cut := ⟨31485,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f31485 : AnnotatedLeaf := [⟨⟨5572194723748141,[0, 6, 2, 9, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1772685195989769,[0, 6, 7, 9, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39599589330120087,[7, 9, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25113124788069938,[11, 7, 8, 1, 5]⟩,.terminal⟩]
def t31485 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c31661 : Cut := ⟨31661,[(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(0,7074237752028440),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-62227497059273)]⟩
def f31661 : AnnotatedLeaf := [⟨⟨14997129721410322,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6553237105181130,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17119917186384500,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33387310024951981,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t31661 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c31735 : Cut := ⟨31735,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4549456359640292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f31735 : AnnotatedLeaf := [⟨⟨564481177294617,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨353258031315299,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22150898706413623,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨48988956122904395,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31735 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c31801 : Cut := ⟨31801,[(66026219018932111,70742377520284405),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-1359848396685640,0),(-12779118145915024,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f31801 : AnnotatedLeaf := [⟨⟨30842214433269152,[2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34021416598276,[2, 7, 10, 1, 11, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11813523627420596,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29367834560639910,[2, 7, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t31801 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c31972 : Cut := ⟨31972,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f31972 : AnnotatedLeaf := [⟨⟨22264148960832055,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11176038728064809,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨21004763297782891,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17612643051248179,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def t31972 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c32089 : Cut := ⟨32089,[(56593902016227524,61310060517579817),(7074237752028440,28296951008113761),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f32089 : AnnotatedLeaf := [⟨⟨36852109578445981,[4, 0, 9, 2, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨217829242085527,[5, 6, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27191069947583184,[0, 5, 6, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨7796585269813242,[5, 6, 10, 1, 7, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32089 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c32112 : Cut := ⟨32112,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,10878787173485113),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-8610882487532389,-4910495890535748),(1359848396685639,2719696793371278),(0,1076360310941548)]⟩
def f32112 : AnnotatedLeaf := [⟨⟨842421225456976,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2894521633883928,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30915288832089623,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨37405362346497407,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t32112 : CornerProof.Search := (.branch (2,1) (.branch (0,0) .done .done) .done)
def c32195 : Cut := ⟨32195,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f32195 : AnnotatedLeaf := [⟨⟨11806057800346397,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨31530955081587478,[0, 9, 8, 2, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3320152436258955,[0, 9, 5, 10, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25400428719735104,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t32195 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done .done))
def cuts : List Cut := [c31485,c31661,c31735,c31801,c31972,c32089,c32112,c32195]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31485,t31485,c31485.box),(f31661,t31661,c31661.box),(f31735,t31735,c31735.box),(f31801,t31801,c31801.box),(f31972,t31972,c31972.box),(f32089,t32089,c32089.box),(f32112,t32112,c32112.box),(f32195,t32195,c32195.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31485 : FifthStrict.CornerKernel.rawCheck f31485 t31485 c31485.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31485 : StrictCut c31485 := physical c31485 f31485 t31485 check31485
theorem check31661 : FifthStrict.CornerKernel.rawCheck f31661 t31661 c31661.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31661 : StrictCut c31661 := physical c31661 f31661 t31661 check31661
theorem check31735 : FifthStrict.CornerKernel.rawCheck f31735 t31735 c31735.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31735 : StrictCut c31735 := physical c31735 f31735 t31735 check31735
theorem check31801 : FifthStrict.CornerKernel.rawCheck f31801 t31801 c31801.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31801 : StrictCut c31801 := physical c31801 f31801 t31801 check31801
theorem check31972 : FifthStrict.CornerKernel.rawCheck f31972 t31972 c31972.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31972 : StrictCut c31972 := physical c31972 f31972 t31972 check31972
theorem check32089 : FifthStrict.CornerKernel.rawCheck f32089 t32089 c32089.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32089 : StrictCut c32089 := physical c32089 f32089 t32089 check32089
theorem check32112 : FifthStrict.CornerKernel.rawCheck f32112 t32112 c32112.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32112 : StrictCut c32112 := physical c32112 f32112 t32112 check32112
theorem check32195 : FifthStrict.CornerKernel.rawCheck f32195 t32195 c32195.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32195 : StrictCut c32195 := physical c32195 f32195 t32195 check32195
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31485
  · exact area31661
  · exact area31735
  · exact area31801
  · exact area31972
  · exact area32089
  · exact area32112
  · exact area32195
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0359
