import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0633
def c12545 : Cut := ⟨12545,[(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f12545 : AnnotatedLeaf := [⟨⟨12600820577210652,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26882657347088017,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2283338632245453,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10074963032731184,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20215814448652628,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t12545 : CornerProof.Search := .done
def c12582 : Cut := ⟨12582,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(10878787173485113,14958332363542030),(9687242798473936,10225422953944710),(0,4079545190056917),(0,4305441243766194)]⟩
def f12582 : AnnotatedLeaf := [⟨⟨7230901523331725,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15258740076769385,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16012841821581126,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21436130896344176,[0, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12118979719901521,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t12582 : CornerProof.Search := .done
def c12599 : Cut := ⟨12599,[(56593902016227524,66026219018932111),(206921454246831877,207805733965835432),(0,7074237752028440),(5439393586742556,8159090380113834),(-5575382839938756,-4305441243766195),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f12599 : AnnotatedLeaf := [⟨⟨1427455533571799,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2327262056983873,[0, 9, 7, 8, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19712659595930431,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨37833747443836100,[0, 9, 7, 2, 10, 1, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10756469407605730,[0, 9, 7, 8, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t12599 : CornerProof.Search := .done
def c12610 : Cut := ⟨12610,[(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(0,7074237752028440),(5439393586742556,8159090380113834),(-5602583861112133,-4305441243766195),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f12610 : AnnotatedLeaf := [⟨⟨1427455533571799,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2327262056983873,[0, 9, 7, 8, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19712659595930431,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨37833747443836100,[0, 9, 7, 2, 10, 1, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10756469407605730,[0, 9, 7, 8, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t12610 : CornerProof.Search := .done
def c12611 : Cut := ⟨12611,[(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(0,7074237752028440),(5439393586742556,8159090380113834),(-5543273255459515,-4305441243766195),(-2039772595028460,-1699810495857050),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f12611 : AnnotatedLeaf := [⟨⟨1427455533571799,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2327262056983873,[0, 9, 7, 8, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19712659595930431,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨37833747443836100,[0, 9, 7, 2, 10, 1, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10756469407605730,[0, 9, 7, 8, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t12611 : CornerProof.Search := .done
def c12641 : Cut := ⟨12641,[(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f12641 : AnnotatedLeaf := [⟨⟨1536317482049639,[8, 10, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20161066025396585,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1002228684176655,[0, 2, 10, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17038903138676937,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨32319078707628118,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t12641 : CornerProof.Search := .done
def c12642 : Cut := ⟨12642,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2039772595028460,-1359848396685640),(0,2152720621883097)]⟩
def f12642 : AnnotatedLeaf := [⟨⟨15834783831776111,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5271488079591920,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20994007260720850,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17611772667569795,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12345542198269258,[0, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t12642 : CornerProof.Search := .done
def c12644 : Cut := ⟨12644,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-538180155470775,-269090077735388)]⟩
def f12644 : AnnotatedLeaf := [⟨⟨16739282241308777,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨9486745713597540,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨21041267026404159,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨3923779045629866,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20866520010987592,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t12644 : CornerProof.Search := .done
def c12658 : Cut := ⟨12658,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12658 : AnnotatedLeaf := [⟨⟨4241288003264968,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1932100299018003,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19686726984898176,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5072628714640189,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨41124850036106597,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t12658 : CornerProof.Search := .done
def c12659 : Cut := ⟨12659,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12659 : AnnotatedLeaf := [⟨⟨4241288003264968,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1932100299018003,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19686726984898176,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5072628714640189,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨41124850036106597,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t12659 : CornerProof.Search := .done
def c12677 : Cut := ⟨12677,[(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f12677 : AnnotatedLeaf := [⟨⟨17300469161576763,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8207762330525099,[0, 9, 7, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨25905719483443958,[0, 9, 2, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8583229881417175,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12060413180964939,[0, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t12677 : CornerProof.Search := .done
def c12737 : Cut := ⟨12737,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f12737 : AnnotatedLeaf := [⟨⟨4540079284215275,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1447865269174425,[2, 7, 10, 1, 3, 4, 5, 12, 0, 6]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3886267227381740,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16925808638812103,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨45257573618344390,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t12737 : CornerProof.Search := .done
def c12738 : Cut := ⟨12738,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f12738 : AnnotatedLeaf := [⟨⟨4540079284215275,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1447865269174425,[2, 7, 10, 1, 3, 4, 5, 12, 0, 6]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3886267227381740,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16925808638812103,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨45257573618344390,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t12738 : CornerProof.Search := .done
def c12762 : Cut := ⟨12762,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12762 : AnnotatedLeaf := [⟨⟨4793434072829651,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3531618773086533,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨53867409460713542,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8413786512680795,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1451345218617412,[6, 2, 10, 1, 5, 0]⟩,.terminal⟩]
def t12762 : CornerProof.Search := .done
def c12841 : Cut := ⟨12841,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f12841 : AnnotatedLeaf := [⟨⟨9587579147526544,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3426387235379448,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6010022645902896,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨11446059069339226,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨41587545939779820,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12841 : CornerProof.Search := .done
def c12862 : Cut := ⟨12862,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12862 : AnnotatedLeaf := [⟨⟨5038933152627735,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨7438646456685479,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨16750405284447659,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9914166727647534,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨32915442416519527,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t12862 : CornerProof.Search := .done
def c12916 : Cut := ⟨12916,[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(1768559438007110,7074237752028440),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12916 : AnnotatedLeaf := [⟨⟨20619126546874619,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨25858351991657562,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨6710776478911064,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3989330559502109,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14880008460982579,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12916 : CornerProof.Search := .done
def c12922 : Cut := ⟨12922,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-13598483966856393,-12918559768513574),(-7534522176590841,-6458161865649292),(-13938446066027803,-13598483966856393),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12922 : AnnotatedLeaf := [⟨⟨4753222625500596,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5780409897521940,[6, 2, 7, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨16667148338278762,[0, 9, 6, 2, 7, 1, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29381225210144925,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15475587966481710,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12922 : CornerProof.Search := .done
def cuts : List Cut := [c12545,c12582,c12599,c12610,c12611,c12641,c12642,c12644,c12658,c12659,c12677,c12737,c12738,c12762,c12841,c12862,c12916,c12922]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12545,t12545,c12545.box),(f12582,t12582,c12582.box),(f12599,t12599,c12599.box),(f12610,t12610,c12610.box),(f12611,t12611,c12611.box),(f12641,t12641,c12641.box),(f12642,t12642,c12642.box),(f12644,t12644,c12644.box),(f12658,t12658,c12658.box),(f12659,t12659,c12659.box),(f12677,t12677,c12677.box),(f12737,t12737,c12737.box),(f12738,t12738,c12738.box),(f12762,t12762,c12762.box),(f12841,t12841,c12841.box),(f12862,t12862,c12862.box),(f12916,t12916,c12916.box),(f12922,t12922,c12922.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12545 : FifthStrict.CornerKernel.rawCheck f12545 t12545 c12545.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12545 : StrictCut c12545 := physical c12545 f12545 t12545 check12545
theorem check12582 : FifthStrict.CornerKernel.rawCheck f12582 t12582 c12582.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12582 : StrictCut c12582 := physical c12582 f12582 t12582 check12582
theorem check12599 : FifthStrict.CornerKernel.rawCheck f12599 t12599 c12599.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12599 : StrictCut c12599 := physical c12599 f12599 t12599 check12599
theorem check12610 : FifthStrict.CornerKernel.rawCheck f12610 t12610 c12610.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12610 : StrictCut c12610 := physical c12610 f12610 t12610 check12610
theorem check12611 : FifthStrict.CornerKernel.rawCheck f12611 t12611 c12611.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12611 : StrictCut c12611 := physical c12611 f12611 t12611 check12611
theorem check12641 : FifthStrict.CornerKernel.rawCheck f12641 t12641 c12641.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12641 : StrictCut c12641 := physical c12641 f12641 t12641 check12641
theorem check12642 : FifthStrict.CornerKernel.rawCheck f12642 t12642 c12642.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12642 : StrictCut c12642 := physical c12642 f12642 t12642 check12642
theorem check12644 : FifthStrict.CornerKernel.rawCheck f12644 t12644 c12644.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12644 : StrictCut c12644 := physical c12644 f12644 t12644 check12644
theorem check12658 : FifthStrict.CornerKernel.rawCheck f12658 t12658 c12658.box = true := check_of_batch batchCheckOK 8 rfl
theorem area12658 : StrictCut c12658 := physical c12658 f12658 t12658 check12658
theorem check12659 : FifthStrict.CornerKernel.rawCheck f12659 t12659 c12659.box = true := check_of_batch batchCheckOK 9 rfl
theorem area12659 : StrictCut c12659 := physical c12659 f12659 t12659 check12659
theorem check12677 : FifthStrict.CornerKernel.rawCheck f12677 t12677 c12677.box = true := check_of_batch batchCheckOK 10 rfl
theorem area12677 : StrictCut c12677 := physical c12677 f12677 t12677 check12677
theorem check12737 : FifthStrict.CornerKernel.rawCheck f12737 t12737 c12737.box = true := check_of_batch batchCheckOK 11 rfl
theorem area12737 : StrictCut c12737 := physical c12737 f12737 t12737 check12737
theorem check12738 : FifthStrict.CornerKernel.rawCheck f12738 t12738 c12738.box = true := check_of_batch batchCheckOK 12 rfl
theorem area12738 : StrictCut c12738 := physical c12738 f12738 t12738 check12738
theorem check12762 : FifthStrict.CornerKernel.rawCheck f12762 t12762 c12762.box = true := check_of_batch batchCheckOK 13 rfl
theorem area12762 : StrictCut c12762 := physical c12762 f12762 t12762 check12762
theorem check12841 : FifthStrict.CornerKernel.rawCheck f12841 t12841 c12841.box = true := check_of_batch batchCheckOK 14 rfl
theorem area12841 : StrictCut c12841 := physical c12841 f12841 t12841 check12841
theorem check12862 : FifthStrict.CornerKernel.rawCheck f12862 t12862 c12862.box = true := check_of_batch batchCheckOK 15 rfl
theorem area12862 : StrictCut c12862 := physical c12862 f12862 t12862 check12862
theorem check12916 : FifthStrict.CornerKernel.rawCheck f12916 t12916 c12916.box = true := check_of_batch batchCheckOK 16 rfl
theorem area12916 : StrictCut c12916 := physical c12916 f12916 t12916 check12916
theorem check12922 : FifthStrict.CornerKernel.rawCheck f12922 t12922 c12922.box = true := check_of_batch batchCheckOK 17 rfl
theorem area12922 : StrictCut c12922 := physical c12922 f12922 t12922 check12922
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12545
  · exact area12582
  · exact area12599
  · exact area12610
  · exact area12611
  · exact area12641
  · exact area12642
  · exact area12644
  · exact area12658
  · exact area12659
  · exact area12677
  · exact area12737
  · exact area12738
  · exact area12762
  · exact area12841
  · exact area12862
  · exact area12916
  · exact area12922
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0633
