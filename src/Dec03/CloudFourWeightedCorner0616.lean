import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0616
def c18444 : Cut := ⟨18444,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18444 : AnnotatedLeaf := [⟨⟨32405119766045968,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨6860774593079364,[0, 9, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨6962148026618089,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨3918968985055052,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨4429052443458557,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨17481530223670903,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t18444 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done (.branch (0,3) .done .done)))
def c18565 : Cut := ⟨18565,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,10878787173485113),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,0)]⟩
def f18565 : AnnotatedLeaf := [⟨⟨12077501759351218,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨801647217252117,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9527991029023303,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10382850545580591,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26880249029594520,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12387354457126185,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t18565 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done .done) (.branch (1,3) .done .done))
def c18621 : Cut := ⟨18621,[(56593902016227524,61310060517579817),(367860363105478894,382008838609535774),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f18621 : AnnotatedLeaf := [⟨⟨12250924740632341,[6, 7, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6279411906768729,[0, 9, 6, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11143278247338623,[0, 5, 2, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28644907207484150,[6, 7, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13685164496682812,[2, 1, 11, 8, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨53907439021278,[0, 5, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t18621 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def c18641 : Cut := ⟨18641,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-21757574346970227,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12532588220009002,-10763603109415486),(-5439393586742557,0),(-6458161865649292,-704767945399238)]⟩
def f18641 : AnnotatedLeaf := [⟨⟨4438813365146935,[4, 6, 2, 1, 11]⟩,.terminal⟩,⟨⟨24243532446183531,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨787395595848996,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15077559399069141,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22342571402151353,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 3 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5167721829527978,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal)))⟩]
def t18641 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))
def c18654 : Cut := ⟨18654,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f18654 : AnnotatedLeaf := [⟨⟨7872363413604130,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24479715405988865,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10621760617855585,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1415457583876514,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5573259734988021,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22095037281614818,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t18654 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) .done .done)))
def c18655 : Cut := ⟨18655,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-14278408165199213),(-10225422953944712,-9687242798473938),(-5439393586742557,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f18655 : AnnotatedLeaf := [⟨⟨3646235390780966,[0, 6, 2, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨12996350620003079,[2, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨244597557651304,[2, 10, 1, 11, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨24165374120111756,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21680456962417006,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9324579386963822,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18655 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,0) .done .done)))
def c18703 : Cut := ⟨18703,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f18703 : AnnotatedLeaf := [⟨⟨4125082599098735,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13945838895952915,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨8287907813033032,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11723704329041954,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18859093367361218,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15115967033440079,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18703 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)
def c18772 : Cut := ⟨18772,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-9518938776799475,-8159090380113836),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f18772 : AnnotatedLeaf := [⟨⟨8010885499241647,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12656938455042756,[2, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29589649956991837,[0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7795778520786172,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4138494971445885,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9865846634419636,[0, 6, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩]
def t18772 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (2,1) .done .done) .done))
def cuts : List Cut := [c18444,c18565,c18621,c18641,c18654,c18655,c18703,c18772]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18444,t18444,c18444.box),(f18565,t18565,c18565.box),(f18621,t18621,c18621.box),(f18641,t18641,c18641.box),(f18654,t18654,c18654.box),(f18655,t18655,c18655.box),(f18703,t18703,c18703.box),(f18772,t18772,c18772.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18444 : FifthStrict.CornerKernel.rawCheck f18444 t18444 c18444.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18444 : StrictCut c18444 := physical c18444 f18444 t18444 check18444
theorem check18565 : FifthStrict.CornerKernel.rawCheck f18565 t18565 c18565.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18565 : StrictCut c18565 := physical c18565 f18565 t18565 check18565
theorem check18621 : FifthStrict.CornerKernel.rawCheck f18621 t18621 c18621.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18621 : StrictCut c18621 := physical c18621 f18621 t18621 check18621
theorem check18641 : FifthStrict.CornerKernel.rawCheck f18641 t18641 c18641.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18641 : StrictCut c18641 := physical c18641 f18641 t18641 check18641
theorem check18654 : FifthStrict.CornerKernel.rawCheck f18654 t18654 c18654.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18654 : StrictCut c18654 := physical c18654 f18654 t18654 check18654
theorem check18655 : FifthStrict.CornerKernel.rawCheck f18655 t18655 c18655.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18655 : StrictCut c18655 := physical c18655 f18655 t18655 check18655
theorem check18703 : FifthStrict.CornerKernel.rawCheck f18703 t18703 c18703.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18703 : StrictCut c18703 := physical c18703 f18703 t18703 check18703
theorem check18772 : FifthStrict.CornerKernel.rawCheck f18772 t18772 c18772.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18772 : StrictCut c18772 := physical c18772 f18772 t18772 check18772
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18444
  · exact area18565
  · exact area18621
  · exact area18641
  · exact area18654
  · exact area18655
  · exact area18703
  · exact area18772
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0616
