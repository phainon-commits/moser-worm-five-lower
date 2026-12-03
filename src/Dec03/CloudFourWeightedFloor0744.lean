import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0744
def c31250 : Cut := ⟨31250,[(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31250 : AnnotatedLeaf := [⟨⟨7600564907081639,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7197380834988439,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7605323158246340,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6520507609220381,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19223812519296220,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23910005009094914,[2, 7, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t31250 : CornerProof.Search := .done
theorem check31250 : FifthStrict.CornerKernel.rawCheck f31250 t31250 c31250.box = true := by decide +kernel
theorem area31250 : StrictCut c31250 := physical c31250 f31250 t31250 check31250
def c31268 : Cut := ⟨31268,[(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31268 : AnnotatedLeaf := [⟨⟨6448330694255057,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2277335874368120,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3286759653431846,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨566896692528854,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19675283557751024,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨39802987565593032,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31268 : CornerProof.Search := .done
theorem check31268 : FifthStrict.CornerKernel.rawCheck f31268 t31268 c31268.box = true := by decide +kernel
theorem area31268 : StrictCut c31268 := physical c31268 f31268 t31268 check31268
def c31283 : Cut := ⟨31283,[(68384298269608258,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-2152720621883098,0)]⟩
def f31283 : AnnotatedLeaf := [⟨⟨5068968054889471,[2, 10, 11, 5, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨34681270973914446,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6286271003373876,[2, 7, 10, 11, 5, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨11324976670177006,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3462640495266481,[2, 7, 10, 11, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨11233466840306653,[2, 7, 1, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t31283 : CornerProof.Search := .done
theorem check31283 : FifthStrict.CornerKernel.rawCheck f31283 t31283 c31283.box = true := by decide +kernel
theorem area31283 : StrictCut c31283 := physical c31283 f31283 t31283 check31283
def c31293 : Cut := ⟨31293,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31293 : AnnotatedLeaf := [⟨⟨786653042342435,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17216850719208984,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30727444597465434,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9113575935264145,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8275469303207799,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5937600440439136,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31293 : CornerProof.Search := .done
theorem check31293 : FifthStrict.CornerKernel.rawCheck f31293 t31293 c31293.box = true := by decide +kernel
theorem area31293 : StrictCut c31293 := physical c31293 f31293 t31293 check31293
def c31370 : Cut := ⟨31370,[(61310060517579817,66026219018932111),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]⟩
def f31370 : AnnotatedLeaf := [⟨⟨7148180407034320,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10950771906344696,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8266499853865834,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨9716762479191504,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14541293222869909,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21434086168621670,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31370 : CornerProof.Search := .done
theorem check31370 : FifthStrict.CornerKernel.rawCheck f31370 t31370 c31370.box = true := by decide +kernel
theorem area31370 : StrictCut c31370 := physical c31370 f31370 t31370 check31370
def c31436 : Cut := ⟨31436,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-4036351166030808),(0,1359848396685639),(-7981583342672834,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31436 : AnnotatedLeaf := [⟨⟨12880514349653464,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19277533689436910,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3689424259042868,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16197056412220743,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1329928390287631,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18683136937286318,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t31436 : CornerProof.Search := .done
theorem check31436 : FifthStrict.CornerKernel.rawCheck f31436 t31436 c31436.box = true := by decide +kernel
theorem area31436 : StrictCut c31436 := physical c31436 f31436 t31436 check31436
def c31533 : Cut := ⟨31533,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11923893944164592,-8610882487532389),(-21757574346970227,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]⟩
def f31533 : AnnotatedLeaf := [⟨⟨9861646665766048,[2, 7, 1, 12, 9]⟩,.terminal⟩,⟨⟨3497335499259827,[9, 2, 7, 1, 8, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18420932592758669,[9, 6, 2, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20162215087525426,[9, 6, 2, 1, 3, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5487176917416968,[9, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14628287275200995,[9, 2, 7, 1, 5]⟩,.terminal⟩]
def t31533 : CornerProof.Search := .done
theorem check31533 : FifthStrict.CornerKernel.rawCheck f31533 t31533 c31533.box = true := by decide +kernel
theorem area31533 : StrictCut c31533 := physical c31533 f31533 t31533 check31533
def c31605 : Cut := ⟨31605,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f31605 : AnnotatedLeaf := [⟨⟨10002757072034926,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3752951606793943,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27892753783792759,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1285482258764203,[0, 9, 6, 2, 1, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨17092013692818861,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12031635623723241,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t31605 : CornerProof.Search := .done
theorem check31605 : FifthStrict.CornerKernel.rawCheck f31605 t31605 c31605.box = true := by decide +kernel
theorem area31605 : StrictCut c31605 := physical c31605 f31605 t31605 check31605
def c31680 : Cut := ⟨31680,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-7803612254326228,-7534522176590841),(-15978218661056262,-15638256561884852),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31680 : AnnotatedLeaf := [⟨⟨22256907532919213,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨15726171708513118,[4, 0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5767608505653132,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11029641475985772,[4, 0, 9, 6, 2, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4607753042887203,[0, 9, 6, 2, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12669511771969495,[0, 9, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31680 : CornerProof.Search := .done
theorem check31680 : FifthStrict.CornerKernel.rawCheck f31680 t31680 c31680.box = true := by decide +kernel
theorem area31680 : StrictCut c31680 := physical c31680 f31680 t31680 check31680
def c31682 : Cut := ⟨31682,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-7803612254326228,-7534522176590841),(-15978218661056262,-15638256561884852),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31682 : AnnotatedLeaf := [⟨⟨22256907532919213,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨15726171708513118,[4, 0, 9, 6, 2, 1, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨5767608505653132,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11029641475985772,[4, 0, 9, 6, 2, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4607753042887203,[0, 9, 6, 2, 1, 3, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨12669511771969495,[0, 9, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31682 : CornerProof.Search := .done
theorem check31682 : FifthStrict.CornerKernel.rawCheck f31682 t31682 c31682.box = true := by decide +kernel
theorem area31682 : StrictCut c31682 := physical c31682 f31682 t31682 check31682
def c31686 : Cut := ⟨31686,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,0)]⟩
def f31686 : AnnotatedLeaf := [⟨⟨2376247671725738,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨11042286419775637,[0, 6, 2, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨12267719768267794,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨5264296294097074,[0, 6, 2, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨19138404795672480,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21968639088389210,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31686 : CornerProof.Search := .done
theorem check31686 : FifthStrict.CornerKernel.rawCheck f31686 t31686 c31686.box = true := by decide +kernel
theorem area31686 : StrictCut c31686 := physical c31686 f31686 t31686 check31686
def c31753 : Cut := ⟨31753,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6996342021120067,-6727251943384680),(-8159090380113836,-6799241983428197),(-8072702332061615,-7803612254326228),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f31753 : AnnotatedLeaf := [⟨⟨4792727043717658,[6, 2, 7, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨12013783907215677,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6165380541865545,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32090841546365020,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11327145292875049,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨5667715705888983,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t31753 : CornerProof.Search := .done
theorem check31753 : FifthStrict.CornerKernel.rawCheck f31753 t31753 c31753.box = true := by decide +kernel
theorem area31753 : StrictCut c31753 := physical c31753 f31753 t31753 check31753
def c31763 : Cut := ⟨31763,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]⟩
def f31763 : AnnotatedLeaf := [⟨⟨4523042495624185,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨5213428321714206,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9796343039878942,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10649313712433432,[2, 7, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27899640228104616,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13975826240172551,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31763 : CornerProof.Search := .done
theorem check31763 : FifthStrict.CornerKernel.rawCheck f31763 t31763 c31763.box = true := by decide +kernel
theorem area31763 : StrictCut c31763 := physical c31763 f31763 t31763 check31763
def c31828 : Cut := ⟨31828,[(70742377520284405,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31828 : AnnotatedLeaf := [⟨⟨1424278512826388,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2514960125377105,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5995342850677364,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨12368766420516510,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨46774150487108881,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2980095641421685,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31828 : CornerProof.Search := .done
theorem check31828 : FifthStrict.CornerKernel.rawCheck f31828 t31828 c31828.box = true := by decide +kernel
theorem area31828 : StrictCut c31828 := physical c31828 f31828 t31828 check31828
def c31835 : Cut := ⟨31835,[(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f31835 : AnnotatedLeaf := [⟨⟨15283055911877483,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16379793101606641,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1804995965271564,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12594398359483607,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12759576486699907,[0, 9, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13235774212988731,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31835 : CornerProof.Search := .done
theorem check31835 : FifthStrict.CornerKernel.rawCheck f31835 t31835 c31835.box = true := by decide +kernel
theorem area31835 : StrictCut c31835 := physical c31835 f31835 t31835 check31835
def c31873 : Cut := ⟨31873,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31873 : AnnotatedLeaf := [⟨⟨11076153200709220,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32624119334949740,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8272138000305694,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3718959942544114,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3808655145842604,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12557568413576561,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t31873 : CornerProof.Search := .done
theorem check31873 : FifthStrict.CornerKernel.rawCheck f31873 t31873 c31873.box = true := by decide +kernel
theorem area31873 : StrictCut c31873 := physical c31873 f31873 t31873 check31873
def c31887 : Cut := ⟨31887,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(0,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-12916323731298583,-11839963420357035),(0,5370279545421079),(-4305441243766195,-2152720621883098)]⟩
def f31887 : AnnotatedLeaf := [⟨⟨125684296672834,[6, 2, 10, 1, 3, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨69977579528429,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11935619804384789,[0, 6, 2, 7, 1, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16839631880551410,[0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨681113310774031,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨42405567166016440,[0, 6, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩]
def t31887 : CornerProof.Search := .done
theorem check31887 : FifthStrict.CornerKernel.rawCheck f31887 t31887 c31887.box = true := by decide +kernel
theorem area31887 : StrictCut c31887 := physical c31887 f31887 t31887 check31887
def c31888 : Cut := ⟨31888,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-12916323731298583,-11839963420357035),(0,5210162527437220),(-4305441243766195,-2152720621883098)]⟩
def f31888 : AnnotatedLeaf := [⟨⟨198496693809813,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49626713482640,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨304929290919508,[0, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16673465827047384,[0, 6, 2, 7, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨16131759894042040,[0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨38699315618626549,[0, 6, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩]
def t31888 : CornerProof.Search := .done
theorem check31888 : FifthStrict.CornerKernel.rawCheck f31888 t31888 c31888.box = true := by decide +kernel
theorem area31888 : StrictCut c31888 := physical c31888 f31888 t31888 check31888
def cuts : List Cut := [c31250,c31268,c31283,c31293,c31370,c31436,c31533,c31605,c31680,c31682,c31686,c31753,c31763,c31828,c31835,c31873,c31887,c31888]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31250
  · exact area31268
  · exact area31283
  · exact area31293
  · exact area31370
  · exact area31436
  · exact area31533
  · exact area31605
  · exact area31680
  · exact area31682
  · exact area31686
  · exact area31753
  · exact area31763
  · exact area31828
  · exact area31835
  · exact area31873
  · exact area31887
  · exact area31888
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0744
