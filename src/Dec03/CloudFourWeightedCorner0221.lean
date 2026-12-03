import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0221
def c27784 : Cut := ⟨27784,[(14148475504056880,16506554754733027),(113187804032455044,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-10878787173485114),(8610882487532388,12909034385085706),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f27784 : AnnotatedLeaf := [⟨⟨13852620494709219,[4, 12, 0, 2, 10, 1, 6]⟩,(.cut 3 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14227051929082192,[4, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5053346678955673,[2, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27093250655719536,[2, 1, 11, 4, 7, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5698395595614238,[9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2196004679676953,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3936924004170122,[9, 8, 10, 1, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩]
def t27784 : CornerProof.Search := (.branch (0,3) .done .done)
theorem check27784 : FifthStrict.CornerKernel.rawCheck f27784 t27784 c27784.box = true := by decide +kernel
theorem area27784 : StrictCut c27784 := physical c27784 f27784 t27784 check27784
def c27955 : Cut := ⟨27955,[(56593902016227524,58951981266903670),(325414936593308252,336026293221350912),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27955 : AnnotatedLeaf := [⟨⟨591550982180803,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨1058924391855927,[5, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1156697900151884,[9, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26886603941517421,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34412061136188558,[2, 10, 1, 4, 12, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨7280940341525235,[2, 1, 11, 5, 12, 9]⟩,.terminal⟩,⟨⟨670815344508104,[0, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t27955 : CornerProof.Search := (.branch (2,1) .done .done)
theorem check27955 : FifthStrict.CornerKernel.rawCheck f27955 t27955 c27955.box = true := by decide +kernel
theorem area27955 : StrictCut c27955 := physical c27955 f27955 t27955 check27955
def c27956 : Cut := ⟨27956,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-6458161865649292,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27956 : AnnotatedLeaf := [⟨⟨11629447963638209,[9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16554270277887807,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1708063298846272,[0, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨667624490125726,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14131152234917574,[9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22736896448140050,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4630139324372294,[9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t27956 : CornerProof.Search := (.branch (0,1) .done .done)
theorem check27956 : FifthStrict.CornerKernel.rawCheck f27956 t27956 c27956.box = true := by decide +kernel
theorem area27956 : StrictCut c27956 := physical c27956 f27956 t27956 check27956
def c29922 : Cut := ⟨29922,[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f29922 : AnnotatedLeaf := [⟨⟨13081180180333917,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4993644944742319,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22702114562346902,[0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8624204414836322,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7491409317953003,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11869161001476853,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3295879616238617,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t29922 : CornerProof.Search := (.branch (1,3) .done .done)
theorem check29922 : FifthStrict.CornerKernel.rawCheck f29922 t29922 c29922.box = true := by decide +kernel
theorem area29922 : StrictCut c29922 := physical c29922 f29922 t29922 check29922
def c30734 : Cut := ⟨30734,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f30734 : AnnotatedLeaf := [⟨⟨315781453116925,[0, 9, 1, 11, 4, 7, 12]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨7079754090538519,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6501420993711614,[0, 9, 8, 5, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18511094963949935,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17190950409665585,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8410923168480296,[0, 9, 8, 5, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 8 true (.side 5 true) (.cut 1 6 true (.side 3 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14047668958465058,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30734 : CornerProof.Search := (.branch (1,3) .done .done)
theorem check30734 : FifthStrict.CornerKernel.rawCheck f30734 t30734 c30734.box = true := by decide +kernel
theorem area30734 : StrictCut c30734 := physical c30734 f30734 t30734 check30734
def c30854 : Cut := ⟨30854,[(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30854 : AnnotatedLeaf := [⟨⟨22773228512835424,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨950519144886493,[0, 9, 7, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7780916345989694,[0, 9, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨20271972442292679,[0, 7, 8, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨4753374883196798,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7866074515026876,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7661508193699969,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t30854 : CornerProof.Search := (.branch (0,3) .done .done)
theorem check30854 : FifthStrict.CornerKernel.rawCheck f30854 t30854 c30854.box = true := by decide +kernel
theorem area30854 : StrictCut c30854 := physical c30854 f30854 t30854 check30854
def c31090 : Cut := ⟨31090,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-6799241983428197,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f31090 : AnnotatedLeaf := [⟨⟨6979124140275954,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17011265270318333,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2643538903416271,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12893852053300844,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8368716793498150,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16496784353637956,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7664312523480425,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31090 : CornerProof.Search := (.branch (1,0) .done .done)
theorem check31090 : FifthStrict.CornerKernel.rawCheck f31090 t31090 c31090.box = true := by decide +kernel
theorem area31090 : StrictCut c31090 := physical c31090 f31090 t31090 check31090
def c32038 : Cut := ⟨32038,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(1359848396685639,4079545190056917),(-4305441243766195,-1076360310941549)]⟩
def f32038 : AnnotatedLeaf := [⟨⟨17568791736309260,[0, 9, 6, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨7505659643908476,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨879992845899472,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6386173368457872,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15560350956112836,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11246425151135384,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12910200336104633,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32038 : CornerProof.Search := (.branch (1,3) .done .done)
theorem check32038 : FifthStrict.CornerKernel.rawCheck f32038 t32038 c32038.box = true := by decide +kernel
theorem area32038 : StrictCut c32038 := physical c32038 f32038 t32038 check32038
def cuts : List Cut := [c27784,c27955,c27956,c29922,c30734,c30854,c31090,c32038]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27784
  · exact area27955
  · exact area27956
  · exact area29922
  · exact area30734
  · exact area30854
  · exact area31090
  · exact area32038
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0221
