import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0702
def c33466 : Cut := ⟨33466,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-8610882487532389,-8072702332061615),(-15808237611470557,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f33466 : AnnotatedLeaf := [⟨⟨5210111366545452,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7881510908994463,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25059635859554831,[0, 9, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6524543338889663,[6, 2, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27381792563943524,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33466 : CornerProof.Search := .done
def c33471 : Cut := ⟨33471,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-7803612254326228,-7534522176590841),(-15978218661056262,-15638256561884852),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f33471 : AnnotatedLeaf := [⟨⟨1109523665676000,[4, 0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13608814864113609,[4, 0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32411846774794973,[4, 0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10808206543952180,[0, 9, 6, 2, 7, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14119202189391172,[6, 2, 7, 1, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t33471 : CornerProof.Search := .done
def c33472 : Cut := ⟨33472,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-8610882487532389,-7770707514296777),(-17678029156913310,-16998104958570491),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f33472 : AnnotatedLeaf := [⟨⟨5284842003806969,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5088603378819264,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32886898392163724,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10202511222911524,[4, 0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨18594739040226452,[4, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t33472 : CornerProof.Search := .done
def c33477 : Cut := ⟨33477,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f33477 : AnnotatedLeaf := [⟨⟨15789185946173284,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17410730124117261,[2, 7, 10, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨529602347948507,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19404942271682421,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18923133348006461,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33477 : CornerProof.Search := .done
def c33509 : Cut := ⟨33509,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-11558711371827934,-11218749272656524),(-8610882487532389,-8072702332061615),(-12578597669342164,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]⟩
def f33509 : AnnotatedLeaf := [⟨⟨10457357902408727,[2, 7, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19497622225325903,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17426039895481394,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17018558812882929,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7658015201828981,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33509 : CornerProof.Search := .done
def c33517 : Cut := ⟨33517,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f33517 : AnnotatedLeaf := [⟨⟨15237083254175963,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1158912878537231,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23736738440684595,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7933173689837040,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨23991685774693105,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33517 : CornerProof.Search := .done
def c33519 : Cut := ⟨33519,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-12918559768513574,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f33519 : AnnotatedLeaf := [⟨⟨14313079631333681,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨21526766811622527,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15781395567719875,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18315895913675176,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2120456113576674,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33519 : CornerProof.Search := .done
def c33558 : Cut := ⟨33558,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f33558 : AnnotatedLeaf := [⟨⟨3216272194297517,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4275018459780805,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10739944090016986,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38908338059176415,[2, 7, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14918021234656210,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33558 : CornerProof.Search := .done
def c33560 : Cut := ⟨33560,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,10611356628042660),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33560 : AnnotatedLeaf := [⟨⟨7350470652286531,[0, 9, 6, 2, 1, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12111910653753619,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23650769744092936,[0, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8575925547224738,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20368517440570110,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33560 : CornerProof.Search := .done
def c33562 : Cut := ⟨33562,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9281026758996403,-8610882487532389),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-226666529533527)]⟩
def f33562 : AnnotatedLeaf := [⟨⟨5773542592637343,[2, 10, 1, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨5606245179522793,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨11018139858998220,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44247033785473608,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5412632621295968,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t33562 : CornerProof.Search := .done
def c33567 : Cut := ⟨33567,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f33567 : AnnotatedLeaf := [⟨⟨12763641988919169,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15399976723478590,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14548498579017929,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2126575318646544,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27218901427865701,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t33567 : CornerProof.Search := .done
def c33581 : Cut := ⟨33581,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11218749272656524,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f33581 : AnnotatedLeaf := [⟨⟨27290969587151051,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11557185786461360,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9971743977961403,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12386147949546323,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10851546736807797,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t33581 : CornerProof.Search := .done
def c33585 : Cut := ⟨33585,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,14148475504056880),(-2719696793371279,0),(-8610882487532389,-8072702332061615),(-8159090380113836,-5439393586742557),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f33585 : AnnotatedLeaf := [⟨⟨105783502303250,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12695949474353279,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨16125902548401336,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5743573545303019,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37386384967567049,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33585 : CornerProof.Search := .done
def c33587 : Cut := ⟨33587,[(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f33587 : AnnotatedLeaf := [⟨⟨6161644722068029,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13312196407555130,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5476561686380854,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30914641219576716,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16192550002347205,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t33587 : CornerProof.Search := .done
def c33593 : Cut := ⟨33593,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f33593 : AnnotatedLeaf := [⟨⟨33665949247106869,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2887646760057435,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2037156742235295,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1349111562972408,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨32117729725555926,[6, 2, 7, 10, 1, 8, 12, 0]⟩,.terminal⟩]
def t33593 : CornerProof.Search := .done
def c33599 : Cut := ⟨33599,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f33599 : AnnotatedLeaf := [⟨⟨7861870314702733,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8588336819279425,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14101342426478496,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2539529893961554,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38966514583505726,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33599 : CornerProof.Search := .done
def c33608 : Cut := ⟨33608,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f33608 : AnnotatedLeaf := [⟨⟨11200840508386259,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17641619337724250,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16532094808466645,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10185501811683098,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16497537571667681,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t33608 : CornerProof.Search := .done
def c33609 : Cut := ⟨33609,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-9687242798473938),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f33609 : AnnotatedLeaf := [⟨⟨11473275067018888,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨14862788410526983,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4522428776573336,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26799996640577536,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14399105143231192,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t33609 : CornerProof.Search := .done
def cuts : List Cut := [c33466,c33471,c33472,c33477,c33509,c33517,c33519,c33558,c33560,c33562,c33567,c33581,c33585,c33587,c33593,c33599,c33608,c33609]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33466,t33466,c33466.box),(f33471,t33471,c33471.box),(f33472,t33472,c33472.box),(f33477,t33477,c33477.box),(f33509,t33509,c33509.box),(f33517,t33517,c33517.box),(f33519,t33519,c33519.box),(f33558,t33558,c33558.box),(f33560,t33560,c33560.box),(f33562,t33562,c33562.box),(f33567,t33567,c33567.box),(f33581,t33581,c33581.box),(f33585,t33585,c33585.box),(f33587,t33587,c33587.box),(f33593,t33593,c33593.box),(f33599,t33599,c33599.box),(f33608,t33608,c33608.box),(f33609,t33609,c33609.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33466 : FifthStrict.CornerKernel.rawCheck f33466 t33466 c33466.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33466 : StrictCut c33466 := physical c33466 f33466 t33466 check33466
theorem check33471 : FifthStrict.CornerKernel.rawCheck f33471 t33471 c33471.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33471 : StrictCut c33471 := physical c33471 f33471 t33471 check33471
theorem check33472 : FifthStrict.CornerKernel.rawCheck f33472 t33472 c33472.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33472 : StrictCut c33472 := physical c33472 f33472 t33472 check33472
theorem check33477 : FifthStrict.CornerKernel.rawCheck f33477 t33477 c33477.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33477 : StrictCut c33477 := physical c33477 f33477 t33477 check33477
theorem check33509 : FifthStrict.CornerKernel.rawCheck f33509 t33509 c33509.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33509 : StrictCut c33509 := physical c33509 f33509 t33509 check33509
theorem check33517 : FifthStrict.CornerKernel.rawCheck f33517 t33517 c33517.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33517 : StrictCut c33517 := physical c33517 f33517 t33517 check33517
theorem check33519 : FifthStrict.CornerKernel.rawCheck f33519 t33519 c33519.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33519 : StrictCut c33519 := physical c33519 f33519 t33519 check33519
theorem check33558 : FifthStrict.CornerKernel.rawCheck f33558 t33558 c33558.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33558 : StrictCut c33558 := physical c33558 f33558 t33558 check33558
theorem check33560 : FifthStrict.CornerKernel.rawCheck f33560 t33560 c33560.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33560 : StrictCut c33560 := physical c33560 f33560 t33560 check33560
theorem check33562 : FifthStrict.CornerKernel.rawCheck f33562 t33562 c33562.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33562 : StrictCut c33562 := physical c33562 f33562 t33562 check33562
theorem check33567 : FifthStrict.CornerKernel.rawCheck f33567 t33567 c33567.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33567 : StrictCut c33567 := physical c33567 f33567 t33567 check33567
theorem check33581 : FifthStrict.CornerKernel.rawCheck f33581 t33581 c33581.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33581 : StrictCut c33581 := physical c33581 f33581 t33581 check33581
theorem check33585 : FifthStrict.CornerKernel.rawCheck f33585 t33585 c33585.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33585 : StrictCut c33585 := physical c33585 f33585 t33585 check33585
theorem check33587 : FifthStrict.CornerKernel.rawCheck f33587 t33587 c33587.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33587 : StrictCut c33587 := physical c33587 f33587 t33587 check33587
theorem check33593 : FifthStrict.CornerKernel.rawCheck f33593 t33593 c33593.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33593 : StrictCut c33593 := physical c33593 f33593 t33593 check33593
theorem check33599 : FifthStrict.CornerKernel.rawCheck f33599 t33599 c33599.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33599 : StrictCut c33599 := physical c33599 f33599 t33599 check33599
theorem check33608 : FifthStrict.CornerKernel.rawCheck f33608 t33608 c33608.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33608 : StrictCut c33608 := physical c33608 f33608 t33608 check33608
theorem check33609 : FifthStrict.CornerKernel.rawCheck f33609 t33609 c33609.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33609 : StrictCut c33609 := physical c33609 f33609 t33609 check33609
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33466
  · exact area33471
  · exact area33472
  · exact area33477
  · exact area33509
  · exact area33517
  · exact area33519
  · exact area33558
  · exact area33560
  · exact area33562
  · exact area33567
  · exact area33581
  · exact area33585
  · exact area33587
  · exact area33593
  · exact area33599
  · exact area33608
  · exact area33609
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0702
