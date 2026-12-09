import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0619
def c8305 : Cut := ⟨8305,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def f8305 : AnnotatedLeaf := [⟨⟨9489322060814772,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨14372193952100140,[0, 9, 8, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3947041326655536,[0, 2, 10, 1, 3, 6, 12]⟩,.terminal⟩,⟨⟨23998889492492579,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨20250147205864907,[0, 2, 10, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t8305 : CornerProof.Search := .done
def c8320 : Cut := ⟨8320,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f8320 : AnnotatedLeaf := [⟨⟨14954748687188945,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8717977149922536,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10394963664076849,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19804058889360020,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18185845647379584,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t8320 : CornerProof.Search := .done
def c8348 : Cut := ⟨8348,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8348 : AnnotatedLeaf := [⟨⟨32291558687458415,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11466865134623790,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13365454548961987,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7615247946518808,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7318467720364933,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8348 : CornerProof.Search := .done
def c8350 : Cut := ⟨8350,[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8350 : AnnotatedLeaf := [⟨⟨32291558687458415,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11466865134623790,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13365454548961987,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7615247946518808,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7318467720364933,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8350 : CornerProof.Search := .done
def c8356 : Cut := ⟨8356,[(61310060517579817,62489100142917890),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8356 : AnnotatedLeaf := [⟨⟨32291558687458415,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11466865134623790,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13365454548961987,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7615247946518808,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7318467720364933,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8356 : CornerProof.Search := .done
def c8357 : Cut := ⟨8357,[(61310060517579817,62489100142917890),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8357 : AnnotatedLeaf := [⟨⟨32291558687458415,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11466865134623790,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13365454548961987,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7615247946518808,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7318467720364933,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8357 : CornerProof.Search := .done
def c8359 : Cut := ⟨8359,[(61310060517579817,62489100142917890),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8359 : AnnotatedLeaf := [⟨⟨32291558687458415,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11466865134623790,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13365454548961987,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7615247946518808,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7318467720364933,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8359 : CornerProof.Search := .done
def c8363 : Cut := ⟨8363,[(61899580330248853,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8363 : AnnotatedLeaf := [⟨⟨32291558687458415,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11466865134623790,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13365454548961987,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨7615247946518808,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨7318467720364933,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8363 : CornerProof.Search := .done
def c8364 : Cut := ⟨8364,[(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(4079545190056917,4759469388399736),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-807270233206162)]⟩
def f8364 : AnnotatedLeaf := [⟨⟨11653711905649153,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9029114563161311,[0, 2, 10, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨11031714428851055,[0, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨31094012026687509,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9249041113578906,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def t8364 : CornerProof.Search := .done
def c8386 : Cut := ⟨8386,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f8386 : AnnotatedLeaf := [⟨⟨8384794436363797,[4, 0, 9, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨6911922586536960,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨342850032432,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨55579327388597031,[4, 0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨1181206776397713,[4, 0, 9, 6, 2, 1, 11]⟩,(.rotate 3 .terminal)⟩]
def t8386 : CornerProof.Search := .done
def c8401 : Cut := ⟨8401,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8401 : AnnotatedLeaf := [⟨⟨6465369131797189,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13088302641151879,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5237008731780545,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38698097701173338,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8568815832024982,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t8401 : CornerProof.Search := .done
def c8404 : Cut := ⟨8404,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f8404 : AnnotatedLeaf := [⟨⟨6465369131797189,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13088302641151879,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5237008731780545,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38698097701173338,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8568815832024982,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t8404 : CornerProof.Search := .done
def c8416 : Cut := ⟨8416,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8416 : AnnotatedLeaf := [⟨⟨23703443677516030,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9651285617052161,[4, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4829750307554917,[4, 0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22768416916282718,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11104697519522108,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t8416 : CornerProof.Search := .done
def c8418 : Cut := ⟨8418,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8418 : AnnotatedLeaf := [⟨⟨23703443677516030,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9651285617052161,[4, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4829750307554917,[4, 0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22768416916282718,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11104697519522108,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t8418 : CornerProof.Search := .done
def c8419 : Cut := ⟨8419,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f8419 : AnnotatedLeaf := [⟨⟨23703443677516030,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9651285617052161,[4, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4829750307554917,[4, 0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22768416916282718,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11104697519522108,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t8419 : CornerProof.Search := .done
def c8420 : Cut := ⟨8420,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8420 : AnnotatedLeaf := [⟨⟨5658856158312142,[6, 2, 7, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7233457406192250,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6746392890319349,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40878221360363998,[6, 2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11540666222740195,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t8420 : CornerProof.Search := .done
def c8430 : Cut := ⟨8430,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8430 : AnnotatedLeaf := [⟨⟨12498851286826007,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9810083414255658,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35945357135314214,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12280921019993638,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1522381181538416,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t8430 : CornerProof.Search := .done
def c8450 : Cut := ⟨8450,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f8450 : AnnotatedLeaf := [⟨⟨17796168987461575,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨35486439972997191,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1291468730333798,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14074663174343547,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3408853172791823,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8450 : CornerProof.Search := .done
def cuts : List Cut := [c8305,c8320,c8348,c8350,c8356,c8357,c8359,c8363,c8364,c8386,c8401,c8404,c8416,c8418,c8419,c8420,c8430,c8450]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8305,t8305,c8305.box),(f8320,t8320,c8320.box),(f8348,t8348,c8348.box),(f8350,t8350,c8350.box),(f8356,t8356,c8356.box),(f8357,t8357,c8357.box),(f8359,t8359,c8359.box),(f8363,t8363,c8363.box),(f8364,t8364,c8364.box),(f8386,t8386,c8386.box),(f8401,t8401,c8401.box),(f8404,t8404,c8404.box),(f8416,t8416,c8416.box),(f8418,t8418,c8418.box),(f8419,t8419,c8419.box),(f8420,t8420,c8420.box),(f8430,t8430,c8430.box),(f8450,t8450,c8450.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8305 : FifthStrict.CornerKernel.rawCheck f8305 t8305 c8305.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8305 : StrictCut c8305 := physical c8305 f8305 t8305 check8305
theorem check8320 : FifthStrict.CornerKernel.rawCheck f8320 t8320 c8320.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8320 : StrictCut c8320 := physical c8320 f8320 t8320 check8320
theorem check8348 : FifthStrict.CornerKernel.rawCheck f8348 t8348 c8348.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8348 : StrictCut c8348 := physical c8348 f8348 t8348 check8348
theorem check8350 : FifthStrict.CornerKernel.rawCheck f8350 t8350 c8350.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8350 : StrictCut c8350 := physical c8350 f8350 t8350 check8350
theorem check8356 : FifthStrict.CornerKernel.rawCheck f8356 t8356 c8356.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8356 : StrictCut c8356 := physical c8356 f8356 t8356 check8356
theorem check8357 : FifthStrict.CornerKernel.rawCheck f8357 t8357 c8357.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8357 : StrictCut c8357 := physical c8357 f8357 t8357 check8357
theorem check8359 : FifthStrict.CornerKernel.rawCheck f8359 t8359 c8359.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8359 : StrictCut c8359 := physical c8359 f8359 t8359 check8359
theorem check8363 : FifthStrict.CornerKernel.rawCheck f8363 t8363 c8363.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8363 : StrictCut c8363 := physical c8363 f8363 t8363 check8363
theorem check8364 : FifthStrict.CornerKernel.rawCheck f8364 t8364 c8364.box = true := check_of_batch batchCheckOK 8 rfl
theorem area8364 : StrictCut c8364 := physical c8364 f8364 t8364 check8364
theorem check8386 : FifthStrict.CornerKernel.rawCheck f8386 t8386 c8386.box = true := check_of_batch batchCheckOK 9 rfl
theorem area8386 : StrictCut c8386 := physical c8386 f8386 t8386 check8386
theorem check8401 : FifthStrict.CornerKernel.rawCheck f8401 t8401 c8401.box = true := check_of_batch batchCheckOK 10 rfl
theorem area8401 : StrictCut c8401 := physical c8401 f8401 t8401 check8401
theorem check8404 : FifthStrict.CornerKernel.rawCheck f8404 t8404 c8404.box = true := check_of_batch batchCheckOK 11 rfl
theorem area8404 : StrictCut c8404 := physical c8404 f8404 t8404 check8404
theorem check8416 : FifthStrict.CornerKernel.rawCheck f8416 t8416 c8416.box = true := check_of_batch batchCheckOK 12 rfl
theorem area8416 : StrictCut c8416 := physical c8416 f8416 t8416 check8416
theorem check8418 : FifthStrict.CornerKernel.rawCheck f8418 t8418 c8418.box = true := check_of_batch batchCheckOK 13 rfl
theorem area8418 : StrictCut c8418 := physical c8418 f8418 t8418 check8418
theorem check8419 : FifthStrict.CornerKernel.rawCheck f8419 t8419 c8419.box = true := check_of_batch batchCheckOK 14 rfl
theorem area8419 : StrictCut c8419 := physical c8419 f8419 t8419 check8419
theorem check8420 : FifthStrict.CornerKernel.rawCheck f8420 t8420 c8420.box = true := check_of_batch batchCheckOK 15 rfl
theorem area8420 : StrictCut c8420 := physical c8420 f8420 t8420 check8420
theorem check8430 : FifthStrict.CornerKernel.rawCheck f8430 t8430 c8430.box = true := check_of_batch batchCheckOK 16 rfl
theorem area8430 : StrictCut c8430 := physical c8430 f8430 t8430 check8430
theorem check8450 : FifthStrict.CornerKernel.rawCheck f8450 t8450 c8450.box = true := check_of_batch batchCheckOK 17 rfl
theorem area8450 : StrictCut c8450 := physical c8450 f8450 t8450 check8450
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8305
  · exact area8320
  · exact area8348
  · exact area8350
  · exact area8356
  · exact area8357
  · exact area8359
  · exact area8363
  · exact area8364
  · exact area8386
  · exact area8401
  · exact area8404
  · exact area8416
  · exact area8418
  · exact area8419
  · exact area8420
  · exact area8430
  · exact area8450
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0619
