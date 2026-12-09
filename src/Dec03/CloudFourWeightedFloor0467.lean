import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0467
def c11467 : Cut := ⟨11467,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f11467 : AnnotatedLeaf := [⟨⟨7158112177268230,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨28490784920487898,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19542560924305096,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16866136015866711,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t11467 : CornerProof.Search := .done
def c11485 : Cut := ⟨11485,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f11485 : AnnotatedLeaf := [⟨⟨200023738741185,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11520084207502443,[6, 2, 7, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28842864867474327,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31494621224209979,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t11485 : CornerProof.Search := .done
def c11486 : Cut := ⟨11486,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f11486 : AnnotatedLeaf := [⟨⟨11354559255565954,[6, 2, 7, 10, 1, 12, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨5641039197610323,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16244783615516576,[2, 7, 10, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38817211969235080,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t11486 : CornerProof.Search := .done
def c11488 : Cut := ⟨11488,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]⟩
def f11488 : AnnotatedLeaf := [⟨⟨11354559255565954,[6, 2, 7, 10, 1, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5641039197610323,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16244783615516576,[2, 7, 10, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38817211969235080,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t11488 : CornerProof.Search := .done
def c11501 : Cut := ⟨11501,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-7534522176590841,-6996342021120067),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4111932016129220,-2152720621883098)]⟩
def f11501 : AnnotatedLeaf := [⟨⟨19818692561730024,[2, 10, 1, 3, 4, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨6604561135340961,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26754502673036122,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18879837667820826,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t11501 : CornerProof.Search := .done
def c11504 : Cut := ⟨11504,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-7534522176590841,-6996342021120067),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11504 : AnnotatedLeaf := [⟨⟨13376662589945974,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21724910135189675,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5742021430471016,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨31213999882321269,[2, 7, 10, 1, 3, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11504 : CornerProof.Search := .done
def c11513 : Cut := ⟨11513,[(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9552697759606245,-9418152720738551),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f11513 : AnnotatedLeaf := [⟨⟨37112721682842114,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3499656042015904,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12637507378940042,[2, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18807708934129874,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11513 : CornerProof.Search := .done
def c11517 : Cut := ⟨11517,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f11517 : AnnotatedLeaf := [⟨⟨21073101999392522,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22660726576531075,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨21463544919765530,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨6860220542238807,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩]
def t11517 : CornerProof.Search := .done
def c11518 : Cut := ⟨11518,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f11518 : AnnotatedLeaf := [⟨⟨5554166706353386,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3463160387344824,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨30297102018179338,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32743164926050386,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11518 : CornerProof.Search := .done
def c11542 : Cut := ⟨11542,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f11542 : AnnotatedLeaf := [⟨⟨8446540156349333,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33174870762958085,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28803955827521208,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1632227291099308,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t11542 : CornerProof.Search := .done
def c11543 : Cut := ⟨11543,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11543 : AnnotatedLeaf := [⟨⟨8446540156349333,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33174870762958085,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28803955827521208,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1632227291099308,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11543 : CornerProof.Search := .done
def c11601 : Cut := ⟨11601,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f11601 : AnnotatedLeaf := [⟨⟨5336936329594971,[9, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨14151336187243456,[9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5794497439592234,[9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46774824081497274,[9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11601 : CornerProof.Search := .done
def c11604 : Cut := ⟨11604,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f11604 : AnnotatedLeaf := [⟨⟨19286876513677803,[0, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8697064658341378,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27758319982227984,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16315332883680769,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11604 : CornerProof.Search := .done
def c11608 : Cut := ⟨11608,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f11608 : AnnotatedLeaf := [⟨⟨5336936329594971,[9, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨14151336187243456,[9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5794497439592234,[9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨46774824081497274,[9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t11608 : CornerProof.Search := .done
def c11612 : Cut := ⟨11612,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f11612 : AnnotatedLeaf := [⟨⟨19286876513677803,[0, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8697064658341378,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27758319982227984,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16315332883680769,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t11612 : CornerProof.Search := .done
def c11620 : Cut := ⟨11620,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6727251943384680,-6458161865649292),(-8159090380113836,-6799241983428197),(-8072702332061615,-7803612254326228),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f11620 : AnnotatedLeaf := [⟨⟨3169194226707693,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23386258277940313,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26258070093477538,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19244071439802389,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11620 : CornerProof.Search := .done
def c11624 : Cut := ⟨11624,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f11624 : AnnotatedLeaf := [⟨⟨8248902893265114,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13729223103750986,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4581983013473825,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨45497485027438009,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t11624 : CornerProof.Search := .done
def c11642 : Cut := ⟨11642,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11642 : AnnotatedLeaf := [⟨⟨1753252631972026,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32207087267058450,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12805384940381699,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25291869198515759,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t11642 : CornerProof.Search := .done
def cuts : List Cut := [c11467,c11485,c11486,c11488,c11501,c11504,c11513,c11517,c11518,c11542,c11543,c11601,c11604,c11608,c11612,c11620,c11624,c11642]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11467,t11467,c11467.box),(f11485,t11485,c11485.box),(f11486,t11486,c11486.box),(f11488,t11488,c11488.box),(f11501,t11501,c11501.box),(f11504,t11504,c11504.box),(f11513,t11513,c11513.box),(f11517,t11517,c11517.box),(f11518,t11518,c11518.box),(f11542,t11542,c11542.box),(f11543,t11543,c11543.box),(f11601,t11601,c11601.box),(f11604,t11604,c11604.box),(f11608,t11608,c11608.box),(f11612,t11612,c11612.box),(f11620,t11620,c11620.box),(f11624,t11624,c11624.box),(f11642,t11642,c11642.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11467 : FifthStrict.CornerKernel.rawCheck f11467 t11467 c11467.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11467 : StrictCut c11467 := physical c11467 f11467 t11467 check11467
theorem check11485 : FifthStrict.CornerKernel.rawCheck f11485 t11485 c11485.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11485 : StrictCut c11485 := physical c11485 f11485 t11485 check11485
theorem check11486 : FifthStrict.CornerKernel.rawCheck f11486 t11486 c11486.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11486 : StrictCut c11486 := physical c11486 f11486 t11486 check11486
theorem check11488 : FifthStrict.CornerKernel.rawCheck f11488 t11488 c11488.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11488 : StrictCut c11488 := physical c11488 f11488 t11488 check11488
theorem check11501 : FifthStrict.CornerKernel.rawCheck f11501 t11501 c11501.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11501 : StrictCut c11501 := physical c11501 f11501 t11501 check11501
theorem check11504 : FifthStrict.CornerKernel.rawCheck f11504 t11504 c11504.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11504 : StrictCut c11504 := physical c11504 f11504 t11504 check11504
theorem check11513 : FifthStrict.CornerKernel.rawCheck f11513 t11513 c11513.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11513 : StrictCut c11513 := physical c11513 f11513 t11513 check11513
theorem check11517 : FifthStrict.CornerKernel.rawCheck f11517 t11517 c11517.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11517 : StrictCut c11517 := physical c11517 f11517 t11517 check11517
theorem check11518 : FifthStrict.CornerKernel.rawCheck f11518 t11518 c11518.box = true := check_of_batch batchCheckOK 8 rfl
theorem area11518 : StrictCut c11518 := physical c11518 f11518 t11518 check11518
theorem check11542 : FifthStrict.CornerKernel.rawCheck f11542 t11542 c11542.box = true := check_of_batch batchCheckOK 9 rfl
theorem area11542 : StrictCut c11542 := physical c11542 f11542 t11542 check11542
theorem check11543 : FifthStrict.CornerKernel.rawCheck f11543 t11543 c11543.box = true := check_of_batch batchCheckOK 10 rfl
theorem area11543 : StrictCut c11543 := physical c11543 f11543 t11543 check11543
theorem check11601 : FifthStrict.CornerKernel.rawCheck f11601 t11601 c11601.box = true := check_of_batch batchCheckOK 11 rfl
theorem area11601 : StrictCut c11601 := physical c11601 f11601 t11601 check11601
theorem check11604 : FifthStrict.CornerKernel.rawCheck f11604 t11604 c11604.box = true := check_of_batch batchCheckOK 12 rfl
theorem area11604 : StrictCut c11604 := physical c11604 f11604 t11604 check11604
theorem check11608 : FifthStrict.CornerKernel.rawCheck f11608 t11608 c11608.box = true := check_of_batch batchCheckOK 13 rfl
theorem area11608 : StrictCut c11608 := physical c11608 f11608 t11608 check11608
theorem check11612 : FifthStrict.CornerKernel.rawCheck f11612 t11612 c11612.box = true := check_of_batch batchCheckOK 14 rfl
theorem area11612 : StrictCut c11612 := physical c11612 f11612 t11612 check11612
theorem check11620 : FifthStrict.CornerKernel.rawCheck f11620 t11620 c11620.box = true := check_of_batch batchCheckOK 15 rfl
theorem area11620 : StrictCut c11620 := physical c11620 f11620 t11620 check11620
theorem check11624 : FifthStrict.CornerKernel.rawCheck f11624 t11624 c11624.box = true := check_of_batch batchCheckOK 16 rfl
theorem area11624 : StrictCut c11624 := physical c11624 f11624 t11624 check11624
theorem check11642 : FifthStrict.CornerKernel.rawCheck f11642 t11642 c11642.box = true := check_of_batch batchCheckOK 17 rfl
theorem area11642 : StrictCut c11642 := physical c11642 f11642 t11642 check11642
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11467
  · exact area11485
  · exact area11486
  · exact area11488
  · exact area11501
  · exact area11504
  · exact area11513
  · exact area11517
  · exact area11518
  · exact area11542
  · exact area11543
  · exact area11601
  · exact area11604
  · exact area11608
  · exact area11612
  · exact area11620
  · exact area11624
  · exact area11642
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0467
