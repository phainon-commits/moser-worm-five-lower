import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0725
def c15517 : Cut := ⟨15517,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15517 : AnnotatedLeaf := [⟨⟨6677289218614123,[0, 9, 5, 3, 1, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1623833156230808,[0, 5, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨997932031959201,[0, 8, 2, 3, 1, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨50584855527384627,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨6422281789082139,[0, 5, 3, 4, 12]⟩,.terminal⟩,⟨⟨5751402314657035,[0, 5, 11, 4]⟩,.terminal⟩]
def t15517 : CornerProof.Search := .done
theorem check15517 : FifthStrict.CornerKernel.rawCheck f15517 t15517 c15517.box = true := by decide +kernel
theorem area15517 : StrictCut c15517 := physical c15517 f15517 t15517 check15517
def c15707 : Cut := ⟨15707,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-2719696793371279),(-6458161865649292,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]⟩
def f15707 : AnnotatedLeaf := [⟨⟨152966743080441,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨17956330843225256,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6310912755004450,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18158243860026411,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16326899673375564,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨13152240163215810,[0, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t15707 : CornerProof.Search := .done
theorem check15707 : FifthStrict.CornerKernel.rawCheck f15707 t15707 c15707.box = true := by decide +kernel
theorem area15707 : StrictCut c15707 := physical c15707 f15707 t15707 check15707
def c15774 : Cut := ⟨15774,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1699810495857050),(-538180155470775,0)]⟩
def f15774 : AnnotatedLeaf := [⟨⟨3191477968797807,[4, 12, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨30844690620433147,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26274636809139841,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4030226274567809,[2, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4486644047634451,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3229918317354878,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15774 : CornerProof.Search := .done
theorem check15774 : FifthStrict.CornerKernel.rawCheck f15774 t15774 c15774.box = true := by decide +kernel
theorem area15774 : StrictCut c15774 := physical c15774 f15774 t15774 check15774
def c15775 : Cut := ⟨15775,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f15775 : AnnotatedLeaf := [⟨⟨5133873567362196,[2, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11277051153057403,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17089353237297373,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24428679390032404,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3185600732063813,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10943035958114744,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15775 : CornerProof.Search := .done
theorem check15775 : FifthStrict.CornerKernel.rawCheck f15775 t15775 c15775.box = true := by decide +kernel
theorem area15775 : StrictCut c15775 := physical c15775 f15775 t15775 check15775
def c15875 : Cut := ⟨15875,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f15875 : AnnotatedLeaf := [⟨⟨11636407562671321,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14140501477440061,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6127006492498809,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15571563997996617,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5795752616617278,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18786361890703847,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t15875 : CornerProof.Search := .done
theorem check15875 : FifthStrict.CornerKernel.rawCheck f15875 t15875 c15875.box = true := by decide +kernel
theorem area15875 : StrictCut c15875 := physical c15875 f15875 t15875 check15875
def c15876 : Cut := ⟨15876,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f15876 : AnnotatedLeaf := [⟨⟨11636407562671321,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14140501477440061,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6127006492498809,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15571563997996617,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5795752616617278,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18786361890703847,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t15876 : CornerProof.Search := .done
theorem check15876 : FifthStrict.CornerKernel.rawCheck f15876 t15876 c15876.box = true := by decide +kernel
theorem area15876 : StrictCut c15876 := physical c15876 f15876 t15876 check15876
def c15882 : Cut := ⟨15882,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f15882 : AnnotatedLeaf := [⟨⟨18422304606192388,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8232558005384455,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20386286935703744,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8021896404024812,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3394760656347804,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13599787430274731,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t15882 : CornerProof.Search := .done
theorem check15882 : FifthStrict.CornerKernel.rawCheck f15882 t15882 c15882.box = true := by decide +kernel
theorem area15882 : StrictCut c15882 := physical c15882 f15882 t15882 check15882
def c15883 : Cut := ⟨15883,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f15883 : AnnotatedLeaf := [⟨⟨18422304606192388,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8232558005384455,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20386286935703744,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8021896404024812,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3394760656347804,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13599787430274731,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t15883 : CornerProof.Search := .done
theorem check15883 : FifthStrict.CornerKernel.rawCheck f15883 t15883 c15883.box = true := by decide +kernel
theorem area15883 : StrictCut c15883 := physical c15883 f15883 t15883 check15883
def c15907 : Cut := ⟨15907,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f15907 : AnnotatedLeaf := [⟨⟨18422304606192388,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8232558005384455,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20386286935703744,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8021896404024812,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3394760656347804,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13599787430274731,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t15907 : CornerProof.Search := .done
theorem check15907 : FifthStrict.CornerKernel.rawCheck f15907 t15907 c15907.box = true := by decide +kernel
theorem area15907 : StrictCut c15907 := physical c15907 f15907 t15907 check15907
def c15908 : Cut := ⟨15908,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f15908 : AnnotatedLeaf := [⟨⟨18422304606192388,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8232558005384455,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20386286935703744,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8021896404024812,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3394760656347804,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13599787430274731,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t15908 : CornerProof.Search := .done
theorem check15908 : FifthStrict.CornerKernel.rawCheck f15908 t15908 c15908.box = true := by decide +kernel
theorem area15908 : StrictCut c15908 := physical c15908 f15908 t15908 check15908
def c15934 : Cut := ⟨15934,[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15934 : AnnotatedLeaf := [⟨⟨13944294845827871,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4627211187350829,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6080300777656057,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨17437606724591550,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14665350617725849,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15302829884775777,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t15934 : CornerProof.Search := .done
theorem check15934 : FifthStrict.CornerKernel.rawCheck f15934 t15934 c15934.box = true := by decide +kernel
theorem area15934 : StrictCut c15934 := physical c15934 f15934 t15934 check15934
def c15937 : Cut := ⟨15937,[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15937 : AnnotatedLeaf := [⟨⟨13944294845827871,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4627211187350829,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6080300777656057,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨17437606724591550,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14665350617725849,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15302829884775777,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t15937 : CornerProof.Search := .done
theorem check15937 : FifthStrict.CornerKernel.rawCheck f15937 t15937 c15937.box = true := by decide +kernel
theorem area15937 : StrictCut c15937 := physical c15937 f15937 t15937 check15937
def c15939 : Cut := ⟨15939,[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15939 : AnnotatedLeaf := [⟨⟨9981600231846693,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8517090881980740,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9483257117239787,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14330249442783444,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16231549950141135,[0, 9, 2, 7, 10, 1, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13513846413936134,[0, 9, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t15939 : CornerProof.Search := .done
theorem check15939 : FifthStrict.CornerKernel.rawCheck f15939 t15939 c15939.box = true := by decide +kernel
theorem area15939 : StrictCut c15939 := physical c15939 f15939 t15939 check15939
def c15963 : Cut := ⟨15963,[(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15963 : AnnotatedLeaf := [⟨⟨13944294845827871,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4627211187350829,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6080300777656057,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨17437606724591550,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14665350617725849,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15302829884775777,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t15963 : CornerProof.Search := .done
theorem check15963 : FifthStrict.CornerKernel.rawCheck f15963 t15963 c15963.box = true := by decide +kernel
theorem area15963 : StrictCut c15963 := physical c15963 f15963 t15963 check15963
def c15964 : Cut := ⟨15964,[(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15964 : AnnotatedLeaf := [⟨⟨13944294845827871,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4627211187350829,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6080300777656057,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨17437606724591550,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14665350617725849,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15302829884775777,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t15964 : CornerProof.Search := .done
theorem check15964 : FifthStrict.CornerKernel.rawCheck f15964 t15964 c15964.box = true := by decide +kernel
theorem area15964 : StrictCut c15964 := physical c15964 f15964 t15964 check15964
def c16042 : Cut := ⟨16042,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-17678029156913310,-16318180760227671),(-11839963420357035,-8769138257862247),(-4079545190056918,-2719696793371279),(-4305441243766195,-1076360310941549)]⟩
def f16042 : AnnotatedLeaf := [⟨⟨2721802241489670,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6636004612784911,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1181977575299159,[4, 6, 2, 7, 10, 1, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17395411725682566,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35522916644497778,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨8599481238173850,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16042 : CornerProof.Search := .done
theorem check16042 : FifthStrict.CornerKernel.rawCheck f16042 t16042 c16042.box = true := by decide +kernel
theorem area16042 : StrictCut c16042 := physical c16042 f16042 t16042 check16042
def c16074 : Cut := ⟨16074,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16074 : AnnotatedLeaf := [⟨⟨13000095800456850,[6, 2, 7, 10, 1, 12, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨33882613822299961,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2130726626570088,[6, 2, 7, 10, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9184985010955732,[2, 7, 1, 3, 5, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨2449280423560029,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11409892354085273,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t16074 : CornerProof.Search := .done
theorem check16074 : FifthStrict.CornerKernel.rawCheck f16074 t16074 c16074.box = true := by decide +kernel
theorem area16074 : StrictCut c16074 := physical c16074 f16074 t16074 check16074
def c16144 : Cut := ⟨16144,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7265432098855454,-6996342021120067),(-18697915454427540,-18357953355256130),(-8341792409797002,-8072702332061615),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16144 : AnnotatedLeaf := [⟨⟨276060064967547,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3412622797178946,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20996292011851303,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36811260669600298,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3295623097795345,[4, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7265735396534493,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t16144 : CornerProof.Search := .done
theorem check16144 : FifthStrict.CornerKernel.rawCheck f16144 t16144 c16144.box = true := by decide +kernel
theorem area16144 : StrictCut c16144 := physical c16144 f16144 t16144 check16144
def cuts : List Cut := [c15517,c15707,c15774,c15775,c15875,c15876,c15882,c15883,c15907,c15908,c15934,c15937,c15939,c15963,c15964,c16042,c16074,c16144]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15517
  · exact area15707
  · exact area15774
  · exact area15775
  · exact area15875
  · exact area15876
  · exact area15882
  · exact area15883
  · exact area15907
  · exact area15908
  · exact area15934
  · exact area15937
  · exact area15939
  · exact area15963
  · exact area15964
  · exact area16042
  · exact area16074
  · exact area16144
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0725
