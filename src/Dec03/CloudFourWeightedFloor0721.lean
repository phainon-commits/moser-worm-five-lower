import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0721
def c11982 : Cut := ⟨11982,[(58951981266903670,61310060517579817),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f11982 : AnnotatedLeaf := [⟨⟨4721986744071052,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1262310554111067,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25469479952304061,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21494611131777713,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨14184777424396631,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨4924428231267409,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t11982 : CornerProof.Search := .done
def c12001 : Cut := ⟨12001,[(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(679924198342819,849905247928524),(-3229080932824647,-3094535893956954),(-4079545190056918,-2719696793371279),(-4305441243766195,-3830975133519696),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12001 : AnnotatedLeaf := [⟨⟨14364917734734296,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨15976259710273805,[0, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨6963118361142522,[0, 2, 10, 1, 3, 8, 5, 12]⟩,.terminal⟩,⟨⟨24328639118369614,[2, 1, 3, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨6930339001293919,[0, 2, 7, 1, 3, 8, 4, 12]⟩,.terminal⟩,⟨⟨3494320112113777,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12001 : CornerProof.Search := .done
def c12002 : Cut := ⟨12002,[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(0,3537118876014220),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3309242844464019),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f12002 : AnnotatedLeaf := [⟨⟨14364917734734296,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15976259710273805,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨6963118361142522,[0, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24328639118369614,[2, 1, 3, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨6930339001293919,[0, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3494320112113777,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t12002 : CornerProof.Search := .done
def c12005 : Cut := ⟨12005,[(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(0,3537118876014220),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12005 : AnnotatedLeaf := [⟨⟨14364917734734296,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨15976259710273805,[0, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨6963118361142522,[0, 2, 10, 1, 3, 8, 5, 12]⟩,.terminal⟩,⟨⟨24328639118369614,[2, 1, 3, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨6930339001293919,[0, 2, 7, 1, 3, 8, 4, 12]⟩,.terminal⟩,⟨⟨3494320112113777,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t12005 : CornerProof.Search := .done
def c12011 : Cut := ⟨12011,[(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(0,3537118876014220),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12011 : AnnotatedLeaf := [⟨⟨14364917734734296,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨15976259710273805,[0, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨6963118361142522,[0, 2, 10, 1, 3, 8, 5, 12]⟩,.terminal⟩,⟨⟨24328639118369614,[2, 1, 3, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨6930339001293919,[0, 2, 7, 1, 3, 8, 4, 12]⟩,.terminal⟩,⟨⟨3494320112113777,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.rotate 10 .terminal)⟩]
def t12011 : CornerProof.Search := .done
def c12288 : Cut := ⟨12288,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12288 : AnnotatedLeaf := [⟨⟨351550770739758,[6, 2, 1, 11, 8, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨2700160826706091,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11552176054293467,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30301947242860043,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5126812571664825,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22024946571663749,[6, 2, 7, 10, 1, 11, 3, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩]
def t12288 : CornerProof.Search := .done
def c12296 : Cut := ⟨12296,[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f12296 : AnnotatedLeaf := [⟨⟨351550770739758,[6, 2, 1, 11, 8, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨2700160826706091,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨11552176054293467,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30301947242860043,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5126812571664825,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22024946571663749,[6, 2, 7, 10, 1, 11, 3, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t12296 : CornerProof.Search := .done
def c12333 : Cut := ⟨12333,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-9348957727213771),(-7534522176590841,-6996342021120067),(-11388730322242229,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f12333 : AnnotatedLeaf := [⟨⟨2303005743751456,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17046819458023454,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3879943028349617,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨17215240177139882,[0, 6, 2, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨15229555829664857,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16383029800998667,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t12333 : CornerProof.Search := .done
def c12336 : Cut := ⟨12336,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f12336 : AnnotatedLeaf := [⟨⟨2303005743751456,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17046819458023454,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3879943028349617,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17215240177139882,[0, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15229555829664857,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16383029800998667,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12336 : CornerProof.Search := .done
def c12337 : Cut := ⟨12337,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12337 : AnnotatedLeaf := [⟨⟨20656812020038109,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7026718620462694,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13488007065117291,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2170716645706099,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14449110389704045,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14266229296899695,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12337 : CornerProof.Search := .done
def c12349 : Cut := ⟨12349,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12349 : AnnotatedLeaf := [⟨⟨5849303148525983,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨156351936481430,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨5328198193405106,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23546194696047318,[6, 2, 7, 10, 1, 11, 3, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨18641172377317307,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18536373686150789,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t12349 : CornerProof.Search := .done
def c12355 : Cut := ⟨12355,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,7074237752028440),(-7139204082599607,-6799241983428197),(-7534522176590841,-6458161865649292),(-9178976677628066,-8839014578456656),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f12355 : AnnotatedLeaf := [⟨⟨10769707900839972,[0, 6, 2, 10, 1, 3, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1470593388703357,[0, 6, 2, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4793291187414108,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨4198470448380197,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17244802796685018,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨33580728315905280,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t12355 : CornerProof.Search := .done
def c12365 : Cut := ⟨12365,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f12365 : AnnotatedLeaf := [⟨⟨2303005743751456,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17046819458023454,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3879943028349617,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17215240177139882,[0, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15229555829664857,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16383029800998667,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12365 : CornerProof.Search := .done
def c12367 : Cut := ⟨12367,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12367 : AnnotatedLeaf := [⟨⟨5057087198772616,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18351036403025877,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27084091252945935,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15609196812668062,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2919456155519370,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3036726214996072,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t12367 : CornerProof.Search := .done
def c12369 : Cut := ⟨12369,[(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f12369 : AnnotatedLeaf := [⟨⟨2945130561586004,[0, 6, 2, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6226303226177361,[12, 9, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨27378751661417530,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3192209350185814,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20263273361310044,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12051925877251181,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12369 : CornerProof.Search := .done
def c12375 : Cut := ⟨12375,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f12375 : AnnotatedLeaf := [⟨⟨2945130561586004,[0, 6, 2, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6226303226177361,[12, 9, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨27378751661417530,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3192209350185814,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20263273361310044,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12051925877251181,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12375 : CornerProof.Search := .done
def c12396 : Cut := ⟨12396,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12396 : AnnotatedLeaf := [⟨⟨22122732617883295,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10726506274737691,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19104803494019871,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13643003238123250,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2232886064344578,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4227662348819248,[6, 2, 7, 10, 1, 11, 3, 12, 0]⟩,.terminal⟩]
def t12396 : CornerProof.Search := .done
def c12409 : Cut := ⟨12409,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f12409 : AnnotatedLeaf := [⟨⟨11276567862774191,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8103700428152820,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2895769308230173,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8885589526780626,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25122004373325637,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15773962538664487,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12409 : CornerProof.Search := .done
def cuts : List Cut := [c11982,c12001,c12002,c12005,c12011,c12288,c12296,c12333,c12336,c12337,c12349,c12355,c12365,c12367,c12369,c12375,c12396,c12409]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11982,t11982,c11982.box),(f12001,t12001,c12001.box),(f12002,t12002,c12002.box),(f12005,t12005,c12005.box),(f12011,t12011,c12011.box),(f12288,t12288,c12288.box),(f12296,t12296,c12296.box),(f12333,t12333,c12333.box),(f12336,t12336,c12336.box),(f12337,t12337,c12337.box),(f12349,t12349,c12349.box),(f12355,t12355,c12355.box),(f12365,t12365,c12365.box),(f12367,t12367,c12367.box),(f12369,t12369,c12369.box),(f12375,t12375,c12375.box),(f12396,t12396,c12396.box),(f12409,t12409,c12409.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11982 : FifthStrict.CornerKernel.rawCheck f11982 t11982 c11982.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11982 : StrictCut c11982 := physical c11982 f11982 t11982 check11982
theorem check12001 : FifthStrict.CornerKernel.rawCheck f12001 t12001 c12001.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12001 : StrictCut c12001 := physical c12001 f12001 t12001 check12001
theorem check12002 : FifthStrict.CornerKernel.rawCheck f12002 t12002 c12002.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12002 : StrictCut c12002 := physical c12002 f12002 t12002 check12002
theorem check12005 : FifthStrict.CornerKernel.rawCheck f12005 t12005 c12005.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12005 : StrictCut c12005 := physical c12005 f12005 t12005 check12005
theorem check12011 : FifthStrict.CornerKernel.rawCheck f12011 t12011 c12011.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12011 : StrictCut c12011 := physical c12011 f12011 t12011 check12011
theorem check12288 : FifthStrict.CornerKernel.rawCheck f12288 t12288 c12288.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12288 : StrictCut c12288 := physical c12288 f12288 t12288 check12288
theorem check12296 : FifthStrict.CornerKernel.rawCheck f12296 t12296 c12296.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12296 : StrictCut c12296 := physical c12296 f12296 t12296 check12296
theorem check12333 : FifthStrict.CornerKernel.rawCheck f12333 t12333 c12333.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12333 : StrictCut c12333 := physical c12333 f12333 t12333 check12333
theorem check12336 : FifthStrict.CornerKernel.rawCheck f12336 t12336 c12336.box = true := check_of_batch batchCheckOK 8 rfl
theorem area12336 : StrictCut c12336 := physical c12336 f12336 t12336 check12336
theorem check12337 : FifthStrict.CornerKernel.rawCheck f12337 t12337 c12337.box = true := check_of_batch batchCheckOK 9 rfl
theorem area12337 : StrictCut c12337 := physical c12337 f12337 t12337 check12337
theorem check12349 : FifthStrict.CornerKernel.rawCheck f12349 t12349 c12349.box = true := check_of_batch batchCheckOK 10 rfl
theorem area12349 : StrictCut c12349 := physical c12349 f12349 t12349 check12349
theorem check12355 : FifthStrict.CornerKernel.rawCheck f12355 t12355 c12355.box = true := check_of_batch batchCheckOK 11 rfl
theorem area12355 : StrictCut c12355 := physical c12355 f12355 t12355 check12355
theorem check12365 : FifthStrict.CornerKernel.rawCheck f12365 t12365 c12365.box = true := check_of_batch batchCheckOK 12 rfl
theorem area12365 : StrictCut c12365 := physical c12365 f12365 t12365 check12365
theorem check12367 : FifthStrict.CornerKernel.rawCheck f12367 t12367 c12367.box = true := check_of_batch batchCheckOK 13 rfl
theorem area12367 : StrictCut c12367 := physical c12367 f12367 t12367 check12367
theorem check12369 : FifthStrict.CornerKernel.rawCheck f12369 t12369 c12369.box = true := check_of_batch batchCheckOK 14 rfl
theorem area12369 : StrictCut c12369 := physical c12369 f12369 t12369 check12369
theorem check12375 : FifthStrict.CornerKernel.rawCheck f12375 t12375 c12375.box = true := check_of_batch batchCheckOK 15 rfl
theorem area12375 : StrictCut c12375 := physical c12375 f12375 t12375 check12375
theorem check12396 : FifthStrict.CornerKernel.rawCheck f12396 t12396 c12396.box = true := check_of_batch batchCheckOK 16 rfl
theorem area12396 : StrictCut c12396 := physical c12396 f12396 t12396 check12396
theorem check12409 : FifthStrict.CornerKernel.rawCheck f12409 t12409 c12409.box = true := check_of_batch batchCheckOK 17 rfl
theorem area12409 : StrictCut c12409 := physical c12409 f12409 t12409 check12409
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11982
  · exact area12001
  · exact area12002
  · exact area12005
  · exact area12011
  · exact area12288
  · exact area12296
  · exact area12333
  · exact area12336
  · exact area12337
  · exact area12349
  · exact area12355
  · exact area12365
  · exact area12367
  · exact area12369
  · exact area12375
  · exact area12396
  · exact area12409
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0721
