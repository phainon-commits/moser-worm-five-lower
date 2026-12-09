import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0045
def c10592 : Cut := ⟨10592,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f10592 : AnnotatedLeaf := [⟨⟨31133170357073134,[4, 9, 8, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨556775049957825,[2, 10, 1, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40367648630896975,[8, 10, 1, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t10592 : CornerProof.Search := (.branch (2,0) .done .done)
def c10637 : Cut := ⟨10637,[(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(253194532778590,4305441243766194)]⟩
def f10637 : AnnotatedLeaf := [⟨⟨42588565136238320,[9, 8, 1, 11, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11410884731270363,[9, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18058144170419251,[9, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t10637 : CornerProof.Search := (.branch (2,3) .done .done)
def c10675 : Cut := ⟨10675,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def f10675 : AnnotatedLeaf := [⟨⟨286497823360663,[0, 7, 2, 1, 3, 6, 12]⟩,.terminal⟩,⟨⟨34706224988451668,[0, 9, 7, 8, 1, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨37064871226115603,[0, 9, 7, 2, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t10675 : CornerProof.Search := (.branch (1,0) .done .done)
def c10680 : Cut := ⟨10680,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]⟩
def f10680 : AnnotatedLeaf := [⟨⟨9579638833009128,[8, 5, 12, 1, 6, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20995737795899265,[10, 0, 2, 1, 6]⟩,.terminal⟩,⟨⟨41482217409019541,[0, 8, 5, 12, 1, 6, 10]⟩,.terminal⟩]
def t10680 : CornerProof.Search := (.branch (1,0) .done .done)
def c10682 : Cut := ⟨10682,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]⟩
def f10682 : AnnotatedLeaf := [⟨⟨9579638833009128,[8, 5, 12, 1, 6, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20995737795899265,[10, 0, 2, 1, 6]⟩,.terminal⟩,⟨⟨41482217409019541,[0, 8, 5, 12, 1, 6, 10]⟩,.terminal⟩]
def t10682 : CornerProof.Search := (.branch (1,0) .done .done)
def c10774 : Cut := ⟨10774,[(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f10774 : AnnotatedLeaf := [⟨⟨26770296760900514,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4467487820003200,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40819809457024221,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t10774 : CornerProof.Search := (.branch (1,1) .done .done)
def c10931 : Cut := ⟨10931,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-7534522176590841,-6996342021120067),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-249044735937946)]⟩
def f10931 : AnnotatedLeaf := [⟨⟨29999824162577818,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13438920927655496,[4, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨28618848947694620,[4, 0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩]
def t10931 : CornerProof.Search := (.branch (2,3) .done .done)
def c10941 : Cut := ⟨10941,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-7534522176590841,-6996342021120067),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10941 : AnnotatedLeaf := [⟨⟨28960737515649833,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨397235069187023,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42699621453091079,[4, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t10941 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c10592,c10637,c10675,c10680,c10682,c10774,c10931,c10941]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10592,t10592,c10592.box),(f10637,t10637,c10637.box),(f10675,t10675,c10675.box),(f10680,t10680,c10680.box),(f10682,t10682,c10682.box),(f10774,t10774,c10774.box),(f10931,t10931,c10931.box),(f10941,t10941,c10941.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10592 : FifthStrict.CornerKernel.rawCheck f10592 t10592 c10592.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10592 : StrictCut c10592 := physical c10592 f10592 t10592 check10592
theorem check10637 : FifthStrict.CornerKernel.rawCheck f10637 t10637 c10637.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10637 : StrictCut c10637 := physical c10637 f10637 t10637 check10637
theorem check10675 : FifthStrict.CornerKernel.rawCheck f10675 t10675 c10675.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10675 : StrictCut c10675 := physical c10675 f10675 t10675 check10675
theorem check10680 : FifthStrict.CornerKernel.rawCheck f10680 t10680 c10680.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10680 : StrictCut c10680 := physical c10680 f10680 t10680 check10680
theorem check10682 : FifthStrict.CornerKernel.rawCheck f10682 t10682 c10682.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10682 : StrictCut c10682 := physical c10682 f10682 t10682 check10682
theorem check10774 : FifthStrict.CornerKernel.rawCheck f10774 t10774 c10774.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10774 : StrictCut c10774 := physical c10774 f10774 t10774 check10774
theorem check10931 : FifthStrict.CornerKernel.rawCheck f10931 t10931 c10931.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10931 : StrictCut c10931 := physical c10931 f10931 t10931 check10931
theorem check10941 : FifthStrict.CornerKernel.rawCheck f10941 t10941 c10941.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10941 : StrictCut c10941 := physical c10941 f10941 t10941 check10941
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10592
  · exact area10637
  · exact area10675
  · exact area10680
  · exact area10682
  · exact area10774
  · exact area10931
  · exact area10941
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0045
