import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0443
def c7614 : Cut := ⟨7614,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f7614 : AnnotatedLeaf := [⟨⟨17568498606017007,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32715482239202977,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21179461509028833,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨594151683679117,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7614 : CornerProof.Search := .done
def c7617 : Cut := ⟨7617,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7617 : AnnotatedLeaf := [⟨⟨3645172325095062,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17369428224382894,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12427178060421855,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38615815428028123,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 5 true (.side 3 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)))⟩]
def t7617 : CornerProof.Search := .done
def c7621 : Cut := ⟨7621,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f7621 : AnnotatedLeaf := [⟨⟨5526902052797571,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4457602594507504,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨45751667856424756,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16321421534198104,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7621 : CornerProof.Search := .done
def c7626 : Cut := ⟨7626,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7626 : AnnotatedLeaf := [⟨⟨10652927318063913,[4, 0, 9, 6, 2, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩,⟨⟨34774830052211627,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10009739360827111,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨16620097306825284,[0, 9, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩]
def t7626 : CornerProof.Search := .done
def c7627 : Cut := ⟨7627,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f7627 : AnnotatedLeaf := [⟨⟨10652927318063913,[4, 0, 9, 6, 2, 1, 11, 3]⟩,(.rotate 4 .terminal)⟩,⟨⟨34774830052211627,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10009739360827111,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨16620097306825284,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩]
def t7627 : CornerProof.Search := .done
def c7630 : Cut := ⟨7630,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7630 : AnnotatedLeaf := [⟨⟨10652927318063913,[4, 0, 9, 6, 2, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩,⟨⟨34774830052211627,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10009739360827111,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨16620097306825284,[0, 9, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩]
def t7630 : CornerProof.Search := .done
def c7631 : Cut := ⟨7631,[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-8341792409797002),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]⟩
def f7631 : AnnotatedLeaf := [⟨⟨10652927318063913,[4, 0, 9, 6, 2, 1, 11, 3]⟩,(.rotate 4 .terminal)⟩,⟨⟨34774830052211627,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10009739360827111,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨16620097306825284,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩]
def t7631 : CornerProof.Search := .done
def c7633 : Cut := ⟨7633,[(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7265432098855454,-6996342021120067),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f7633 : AnnotatedLeaf := [⟨⟨14509257958820672,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨4688356528151198,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨35588025435565600,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨17271954115390464,[2, 7, 1, 8, 5, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩]
def t7633 : CornerProof.Search := .done
def c7641 : Cut := ⟨7641,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f7641 : AnnotatedLeaf := [⟨⟨1684874588600926,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨9966784984306498,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30273737301528683,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30132197163491827,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t7641 : CornerProof.Search := .done
def c7648 : Cut := ⟨7648,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7648 : AnnotatedLeaf := [⟨⟨14509257958820672,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨4688356528151198,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨35588025435565600,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨17271954115390464,[2, 7, 1, 8, 5, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩]
def t7648 : CornerProof.Search := .done
def c7653 : Cut := ⟨7653,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f7653 : AnnotatedLeaf := [⟨⟨16978781795994895,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨42827988021644381,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6702186132837832,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨5548638087450826,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t7653 : CornerProof.Search := .done
def c7671 : Cut := ⟨7671,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f7671 : AnnotatedLeaf := [⟨⟨6310152475328996,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14156738661606930,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38163506883380791,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨13427196017611217,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t7671 : CornerProof.Search := .done
def c7672 : Cut := ⟨7672,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f7672 : AnnotatedLeaf := [⟨⟨6310152475328996,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14156738661606930,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38163506883380791,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨13427196017611217,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t7672 : CornerProof.Search := .done
def c7673 : Cut := ⟨7673,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f7673 : AnnotatedLeaf := [⟨⟨8464562048848595,[2, 10, 1, 11, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12225778297637767,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨34594024397005587,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16773229294435985,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t7673 : CornerProof.Search := .done
def c7679 : Cut := ⟨7679,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f7679 : AnnotatedLeaf := [⟨⟨9468598666526032,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28380104008513371,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22012193696567922,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨12196697666320608,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t7679 : CornerProof.Search := .done
def c7695 : Cut := ⟨7695,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7695 : AnnotatedLeaf := [⟨⟨19565528797544088,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5678492068860259,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28690433843915659,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18123139327607928,[0, 6, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t7695 : CornerProof.Search := .done
def c7699 : Cut := ⟨7699,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7699 : AnnotatedLeaf := [⟨⟨30144189822850550,[0, 9, 6, 2, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨3825097539689210,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2711498080321642,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨35376808595066532,[0, 6, 2, 1, 3, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩]
def t7699 : CornerProof.Search := .done
def c7706 : Cut := ⟨7706,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7706 : AnnotatedLeaf := [⟨⟨6411869833453911,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨28502786573611264,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20106871776989969,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17036065853872790,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t7706 : CornerProof.Search := .done
def cuts : List Cut := [c7614,c7617,c7621,c7626,c7627,c7630,c7631,c7633,c7641,c7648,c7653,c7671,c7672,c7673,c7679,c7695,c7699,c7706]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7614,t7614,c7614.box),(f7617,t7617,c7617.box),(f7621,t7621,c7621.box),(f7626,t7626,c7626.box),(f7627,t7627,c7627.box),(f7630,t7630,c7630.box),(f7631,t7631,c7631.box),(f7633,t7633,c7633.box),(f7641,t7641,c7641.box),(f7648,t7648,c7648.box),(f7653,t7653,c7653.box),(f7671,t7671,c7671.box),(f7672,t7672,c7672.box),(f7673,t7673,c7673.box),(f7679,t7679,c7679.box),(f7695,t7695,c7695.box),(f7699,t7699,c7699.box),(f7706,t7706,c7706.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7614 : FifthStrict.CornerKernel.rawCheck f7614 t7614 c7614.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7614 : StrictCut c7614 := physical c7614 f7614 t7614 check7614
theorem check7617 : FifthStrict.CornerKernel.rawCheck f7617 t7617 c7617.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7617 : StrictCut c7617 := physical c7617 f7617 t7617 check7617
theorem check7621 : FifthStrict.CornerKernel.rawCheck f7621 t7621 c7621.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7621 : StrictCut c7621 := physical c7621 f7621 t7621 check7621
theorem check7626 : FifthStrict.CornerKernel.rawCheck f7626 t7626 c7626.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7626 : StrictCut c7626 := physical c7626 f7626 t7626 check7626
theorem check7627 : FifthStrict.CornerKernel.rawCheck f7627 t7627 c7627.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7627 : StrictCut c7627 := physical c7627 f7627 t7627 check7627
theorem check7630 : FifthStrict.CornerKernel.rawCheck f7630 t7630 c7630.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7630 : StrictCut c7630 := physical c7630 f7630 t7630 check7630
theorem check7631 : FifthStrict.CornerKernel.rawCheck f7631 t7631 c7631.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7631 : StrictCut c7631 := physical c7631 f7631 t7631 check7631
theorem check7633 : FifthStrict.CornerKernel.rawCheck f7633 t7633 c7633.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7633 : StrictCut c7633 := physical c7633 f7633 t7633 check7633
theorem check7641 : FifthStrict.CornerKernel.rawCheck f7641 t7641 c7641.box = true := check_of_batch batchCheckOK 8 rfl
theorem area7641 : StrictCut c7641 := physical c7641 f7641 t7641 check7641
theorem check7648 : FifthStrict.CornerKernel.rawCheck f7648 t7648 c7648.box = true := check_of_batch batchCheckOK 9 rfl
theorem area7648 : StrictCut c7648 := physical c7648 f7648 t7648 check7648
theorem check7653 : FifthStrict.CornerKernel.rawCheck f7653 t7653 c7653.box = true := check_of_batch batchCheckOK 10 rfl
theorem area7653 : StrictCut c7653 := physical c7653 f7653 t7653 check7653
theorem check7671 : FifthStrict.CornerKernel.rawCheck f7671 t7671 c7671.box = true := check_of_batch batchCheckOK 11 rfl
theorem area7671 : StrictCut c7671 := physical c7671 f7671 t7671 check7671
theorem check7672 : FifthStrict.CornerKernel.rawCheck f7672 t7672 c7672.box = true := check_of_batch batchCheckOK 12 rfl
theorem area7672 : StrictCut c7672 := physical c7672 f7672 t7672 check7672
theorem check7673 : FifthStrict.CornerKernel.rawCheck f7673 t7673 c7673.box = true := check_of_batch batchCheckOK 13 rfl
theorem area7673 : StrictCut c7673 := physical c7673 f7673 t7673 check7673
theorem check7679 : FifthStrict.CornerKernel.rawCheck f7679 t7679 c7679.box = true := check_of_batch batchCheckOK 14 rfl
theorem area7679 : StrictCut c7679 := physical c7679 f7679 t7679 check7679
theorem check7695 : FifthStrict.CornerKernel.rawCheck f7695 t7695 c7695.box = true := check_of_batch batchCheckOK 15 rfl
theorem area7695 : StrictCut c7695 := physical c7695 f7695 t7695 check7695
theorem check7699 : FifthStrict.CornerKernel.rawCheck f7699 t7699 c7699.box = true := check_of_batch batchCheckOK 16 rfl
theorem area7699 : StrictCut c7699 := physical c7699 f7699 t7699 check7699
theorem check7706 : FifthStrict.CornerKernel.rawCheck f7706 t7706 c7706.box = true := check_of_batch batchCheckOK 17 rfl
theorem area7706 : StrictCut c7706 := physical c7706 f7706 t7706 check7706
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7614
  · exact area7617
  · exact area7621
  · exact area7626
  · exact area7627
  · exact area7630
  · exact area7631
  · exact area7633
  · exact area7641
  · exact area7648
  · exact area7653
  · exact area7671
  · exact area7672
  · exact area7673
  · exact area7679
  · exact area7695
  · exact area7699
  · exact area7706
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0443
