import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0516
def c6225 : Cut := ⟨6225,[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6225 : AnnotatedLeaf := [⟨⟨25452399276081042,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25726723329491292,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11998660411333847,[5, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8879811021021753,[0, 2, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t6225 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) (.branch (1,1) .done .done) .done))
def c6288 : Cut := ⟨6288,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6288 : AnnotatedLeaf := [⟨⟨19563125892955705,[0, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22966780758856039,[9, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨4868505048186086,[0, 7, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24659182337930104,[0, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t6288 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) (.branch (1,3) .done .done))
def c6439 : Cut := ⟨6439,[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6439 : AnnotatedLeaf := [⟨⟨23964201975529037,[4, 12, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2472545442774272,[9, 6, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26812391582358373,[4, 0, 2, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18808455037266252,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t6439 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
def c6564 : Cut := ⟨6564,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(3022088288191293,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6564 : AnnotatedLeaf := [⟨⟨3087228569374362,[9, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1526056551179914,[4, 0, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27576985921668353,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨39867322995705304,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t6564 : CornerProof.Search := (.branch (0,3) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)
def c6575 : Cut := ⟨6575,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,15031980809112332),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6575 : AnnotatedLeaf := [⟨⟨4572771386824798,[4, 0, 9, 2, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25762696832608906,[4, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨3639737449477173,[4, 0, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38082388369017057,[9, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t6575 : CornerProof.Search := (.branch (0,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)
def c6824 : Cut := ⟨6824,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(-8610882487532389,-6458161865649292),(-9518938776799475,-8839014578456656),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f6824 : AnnotatedLeaf := [⟨⟨165065501031753,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨23318212250959453,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22129493327456816,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26444822958479912,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6824 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)
def c6909 : Cut := ⟨6909,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6909 : AnnotatedLeaf := [⟨⟨22558751511580977,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22617915984373722,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨544470638770626,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26336455903202609,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6909 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c6952 : Cut := ⟨6952,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6952 : AnnotatedLeaf := [⟨⟨1826768527598094,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28374864168067611,[0, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27289291149613125,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 1 3 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14566670192649104,[0, 9, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t6952 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)
def cuts : List Cut := [c6225,c6288,c6439,c6564,c6575,c6824,c6909,c6952]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6225,t6225,c6225.box),(f6288,t6288,c6288.box),(f6439,t6439,c6439.box),(f6564,t6564,c6564.box),(f6575,t6575,c6575.box),(f6824,t6824,c6824.box),(f6909,t6909,c6909.box),(f6952,t6952,c6952.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6225 : FifthStrict.CornerKernel.rawCheck f6225 t6225 c6225.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6225 : StrictCut c6225 := physical c6225 f6225 t6225 check6225
theorem check6288 : FifthStrict.CornerKernel.rawCheck f6288 t6288 c6288.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6288 : StrictCut c6288 := physical c6288 f6288 t6288 check6288
theorem check6439 : FifthStrict.CornerKernel.rawCheck f6439 t6439 c6439.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6439 : StrictCut c6439 := physical c6439 f6439 t6439 check6439
theorem check6564 : FifthStrict.CornerKernel.rawCheck f6564 t6564 c6564.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6564 : StrictCut c6564 := physical c6564 f6564 t6564 check6564
theorem check6575 : FifthStrict.CornerKernel.rawCheck f6575 t6575 c6575.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6575 : StrictCut c6575 := physical c6575 f6575 t6575 check6575
theorem check6824 : FifthStrict.CornerKernel.rawCheck f6824 t6824 c6824.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6824 : StrictCut c6824 := physical c6824 f6824 t6824 check6824
theorem check6909 : FifthStrict.CornerKernel.rawCheck f6909 t6909 c6909.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6909 : StrictCut c6909 := physical c6909 f6909 t6909 check6909
theorem check6952 : FifthStrict.CornerKernel.rawCheck f6952 t6952 c6952.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6952 : StrictCut c6952 := physical c6952 f6952 t6952 check6952
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6225
  · exact area6288
  · exact area6439
  · exact area6564
  · exact area6575
  · exact area6824
  · exact area6909
  · exact area6952
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0516
