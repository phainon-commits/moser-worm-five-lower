import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0608
def c5625 : Cut := ⟨5625,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5625 : AnnotatedLeaf := [⟨⟨3679591063587670,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14040994191471731,[6, 2, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨13889502251321430,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16361614988243505,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24085891543303597,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5625 : CornerProof.Search := .done
def c5642 : Cut := ⟨5642,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f5642 : AnnotatedLeaf := [⟨⟨17103201842180334,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2593936692109515,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4935029411635435,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20596071071143838,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨26829355020858811,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩]
def t5642 : CornerProof.Search := .done
def c5643 : Cut := ⟨5643,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f5643 : AnnotatedLeaf := [⟨⟨17103201842180334,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2593936692109515,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4935029411635435,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20596071071143838,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨26829355020858811,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩]
def t5643 : CornerProof.Search := .done
def c5715 : Cut := ⟨5715,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f5715 : AnnotatedLeaf := [⟨⟨19516244377099745,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11812881954545047,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7961919914085713,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3884666619816309,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28881881172381120,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩]
def t5715 : CornerProof.Search := .done
def c5716 : Cut := ⟨5716,[(70742377520284405,73100456770960552),(344869090411386463,345090160341137351),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5716 : AnnotatedLeaf := [⟨⟨11988446247368757,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14690698980789616,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3017857645747996,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨3456373790421924,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨38904217373599641,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t5716 : CornerProof.Search := .done
def c5717 : Cut := ⟨5717,[(70742377520284405,73100456770960552),(345090160341137351,345311230270888240),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5717 : AnnotatedLeaf := [⟨⟨11988446247368757,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14690698980789616,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3017857645747996,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨3456373790421924,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨38904217373599641,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t5717 : CornerProof.Search := .done
def c5718 : Cut := ⟨5718,[(70742377520284405,73100456770960552),(345311230270888240,345532300200639129),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5718 : AnnotatedLeaf := [⟨⟨11988446247368757,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14690698980789616,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3017857645747996,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨3456373790421924,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨38904217373599641,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t5718 : CornerProof.Search := .done
def c5719 : Cut := ⟨5719,[(70742377520284405,73100456770960552),(345532300200639129,345753370130390018),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5719 : AnnotatedLeaf := [⟨⟨11988446247368757,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14690698980789616,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3017857645747996,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨3456373790421924,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨38904217373599641,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t5719 : CornerProof.Search := .done
def c5731 : Cut := ⟨5731,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5731 : AnnotatedLeaf := [⟨⟨11208948307162007,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨12571776610983116,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5941575719728596,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨99735492468383,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨42235557907585830,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t5731 : CornerProof.Search := .done
def c5735 : Cut := ⟨5735,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5735 : AnnotatedLeaf := [⟨⟨11988446247368757,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14690698980789616,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3017857645747996,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨3456373790421924,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨38904217373599641,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t5735 : CornerProof.Search := .done
def c5740 : Cut := ⟨5740,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5740 : AnnotatedLeaf := [⟨⟨14884394606731668,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16025935190820976,[6, 2, 7, 1, 3, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15115215616849452,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8775114354423782,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17256934269102056,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5740 : CornerProof.Search := .done
def c5753 : Cut := ⟨5753,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5753 : AnnotatedLeaf := [⟨⟨23718712128935358,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨11276377846898713,[12, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21135754203911055,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6852352573545805,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9074397284637002,[6, 2, 7, 1, 11, 12, 0]⟩,.terminal⟩]
def t5753 : CornerProof.Search := .done
def c5755 : Cut := ⟨5755,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f5755 : AnnotatedLeaf := [⟨⟨19887402812181917,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩,⟨⟨15619820912286044,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨191022304084966,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨35707971281741982,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,.terminal⟩,⟨⟨651376727633024,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,.terminal⟩]
def t5755 : CornerProof.Search := .done
def c5760 : Cut := ⟨5760,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5760 : AnnotatedLeaf := [⟨⟨9078515871460912,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨17385593302043965,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨30023163443148352,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2107255952875204,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13463065468399501,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t5760 : CornerProof.Search := .done
def c5777 : Cut := ⟨5777,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8872850032385096),(-5439393586742557,-2719696793371279),(-2152720621883098,-227237946254248)]⟩
def f5777 : AnnotatedLeaf := [⟨⟨7615505472744651,[2, 7, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4752580304107342,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨28016932841490982,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21563911708715545,[2, 7, 10, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10108663710869414,[2, 10, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t5777 : CornerProof.Search := .done
def c5896 : Cut := ⟨5896,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f5896 : AnnotatedLeaf := [⟨⟨1558142428710717,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨18986677462500862,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨21088900843058120,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨17011903717612775,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13411969586045460,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t5896 : CornerProof.Search := .done
def c5919 : Cut := ⟨5919,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5919 : AnnotatedLeaf := [⟨⟨3669834036679204,[7, 0, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1059729635470106,[9, 8, 5, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨10640924273573302,[7, 0, 8, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨31709917930310746,[7, 12, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨24977188161894575,[0, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5919 : CornerProof.Search := .done
def c5929 : Cut := ⟨5929,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f5929 : AnnotatedLeaf := [⟨⟨3558543312803206,[0, 9, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨16155094681139072,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨1069332245564653,[9, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 2 true (.side 7 true) .terminal .terminal))⟩,⟨⟨18578829967036715,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨32695793831384288,[0, 9, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t5929 : CornerProof.Search := .done
def cuts : List Cut := [c5625,c5642,c5643,c5715,c5716,c5717,c5718,c5719,c5731,c5735,c5740,c5753,c5755,c5760,c5777,c5896,c5919,c5929]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5625,t5625,c5625.box),(f5642,t5642,c5642.box),(f5643,t5643,c5643.box),(f5715,t5715,c5715.box),(f5716,t5716,c5716.box),(f5717,t5717,c5717.box),(f5718,t5718,c5718.box),(f5719,t5719,c5719.box),(f5731,t5731,c5731.box),(f5735,t5735,c5735.box),(f5740,t5740,c5740.box),(f5753,t5753,c5753.box),(f5755,t5755,c5755.box),(f5760,t5760,c5760.box),(f5777,t5777,c5777.box),(f5896,t5896,c5896.box),(f5919,t5919,c5919.box),(f5929,t5929,c5929.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5625 : FifthStrict.CornerKernel.rawCheck f5625 t5625 c5625.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5625 : StrictCut c5625 := physical c5625 f5625 t5625 check5625
theorem check5642 : FifthStrict.CornerKernel.rawCheck f5642 t5642 c5642.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5642 : StrictCut c5642 := physical c5642 f5642 t5642 check5642
theorem check5643 : FifthStrict.CornerKernel.rawCheck f5643 t5643 c5643.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5643 : StrictCut c5643 := physical c5643 f5643 t5643 check5643
theorem check5715 : FifthStrict.CornerKernel.rawCheck f5715 t5715 c5715.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5715 : StrictCut c5715 := physical c5715 f5715 t5715 check5715
theorem check5716 : FifthStrict.CornerKernel.rawCheck f5716 t5716 c5716.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5716 : StrictCut c5716 := physical c5716 f5716 t5716 check5716
theorem check5717 : FifthStrict.CornerKernel.rawCheck f5717 t5717 c5717.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5717 : StrictCut c5717 := physical c5717 f5717 t5717 check5717
theorem check5718 : FifthStrict.CornerKernel.rawCheck f5718 t5718 c5718.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5718 : StrictCut c5718 := physical c5718 f5718 t5718 check5718
theorem check5719 : FifthStrict.CornerKernel.rawCheck f5719 t5719 c5719.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5719 : StrictCut c5719 := physical c5719 f5719 t5719 check5719
theorem check5731 : FifthStrict.CornerKernel.rawCheck f5731 t5731 c5731.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5731 : StrictCut c5731 := physical c5731 f5731 t5731 check5731
theorem check5735 : FifthStrict.CornerKernel.rawCheck f5735 t5735 c5735.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5735 : StrictCut c5735 := physical c5735 f5735 t5735 check5735
theorem check5740 : FifthStrict.CornerKernel.rawCheck f5740 t5740 c5740.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5740 : StrictCut c5740 := physical c5740 f5740 t5740 check5740
theorem check5753 : FifthStrict.CornerKernel.rawCheck f5753 t5753 c5753.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5753 : StrictCut c5753 := physical c5753 f5753 t5753 check5753
theorem check5755 : FifthStrict.CornerKernel.rawCheck f5755 t5755 c5755.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5755 : StrictCut c5755 := physical c5755 f5755 t5755 check5755
theorem check5760 : FifthStrict.CornerKernel.rawCheck f5760 t5760 c5760.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5760 : StrictCut c5760 := physical c5760 f5760 t5760 check5760
theorem check5777 : FifthStrict.CornerKernel.rawCheck f5777 t5777 c5777.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5777 : StrictCut c5777 := physical c5777 f5777 t5777 check5777
theorem check5896 : FifthStrict.CornerKernel.rawCheck f5896 t5896 c5896.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5896 : StrictCut c5896 := physical c5896 f5896 t5896 check5896
theorem check5919 : FifthStrict.CornerKernel.rawCheck f5919 t5919 c5919.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5919 : StrictCut c5919 := physical c5919 f5919 t5919 check5919
theorem check5929 : FifthStrict.CornerKernel.rawCheck f5929 t5929 c5929.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5929 : StrictCut c5929 := physical c5929 f5929 t5929 check5929
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5625
  · exact area5642
  · exact area5643
  · exact area5715
  · exact area5716
  · exact area5717
  · exact area5718
  · exact area5719
  · exact area5731
  · exact area5735
  · exact area5740
  · exact area5753
  · exact area5755
  · exact area5760
  · exact area5777
  · exact area5896
  · exact area5919
  · exact area5929
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0608
