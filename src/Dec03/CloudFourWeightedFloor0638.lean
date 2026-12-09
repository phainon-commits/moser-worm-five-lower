import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0638
def c16119 : Cut := ⟨16119,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16119 : AnnotatedLeaf := [⟨⟨11753060520795412,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8774993657953769,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18408222516282439,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6003765452667019,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27117551890229296,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16119 : CornerProof.Search := .done
def c16120 : Cut := ⟨16120,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16120 : AnnotatedLeaf := [⟨⟨11753060520795412,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8774993657953769,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18408222516282439,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6003765452667019,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27117551890229296,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16120 : CornerProof.Search := .done
def c16121 : Cut := ⟨16121,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16121 : AnnotatedLeaf := [⟨⟨11753060520795412,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨8774993657953769,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18408222516282439,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6003765452667019,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27117551890229296,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16121 : CornerProof.Search := .done
def c16134 : Cut := ⟨16134,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16134 : AnnotatedLeaf := [⟨⟨13573395471740819,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4082286589275580,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20932596845652969,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25863912629995788,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7605402501262778,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t16134 : CornerProof.Search := .done
def c16136 : Cut := ⟨16136,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f16136 : AnnotatedLeaf := [⟨⟨16044273488215659,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4562011746883055,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3859326193893918,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5247647031970937,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨42344335576964364,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16136 : CornerProof.Search := .done
def c16173 : Cut := ⟨16173,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(1768559438007110,7074237752028440),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-9518938776799475,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16173 : AnnotatedLeaf := [⟨⟨17710143190644726,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6516449764386179,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5701323379117312,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4955532828513708,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨37174144875266009,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t16173 : CornerProof.Search := .done
def c16197 : Cut := ⟨16197,[(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-10878787173485114,-9518938776799475),(-6458161865649292,-6189071787913905),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f16197 : AnnotatedLeaf := [⟨⟨17106714649889683,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1415147880337339,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13960974521522988,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨771773005058415,[0, 6, 2, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38802983981119509,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16197 : CornerProof.Search := .done
def c16198 : Cut := ⟨16198,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16198 : AnnotatedLeaf := [⟨⟨11761850034058564,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨22755734874558054,[2, 7, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8205767055746189,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16622741260685821,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12711500812879306,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t16198 : CornerProof.Search := .done
def c16220 : Cut := ⟨16220,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5381801554707744,-5112711476972357),(-5439393586742557,-2719696793371279),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f16220 : AnnotatedLeaf := [⟨⟨1743518875996601,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨1013538266673867,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨41448214799487330,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17431334399260924,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10420987696509211,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t16220 : CornerProof.Search := .done
def c16224 : Cut := ⟨16224,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f16224 : AnnotatedLeaf := [⟨⟨6194435040832582,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1228141347387270,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18116219438795903,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22390425521260712,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24128372689651466,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16224 : CornerProof.Search := .done
def c16225 : Cut := ⟨16225,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f16225 : AnnotatedLeaf := [⟨⟨6194435040832582,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1228141347387270,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18116219438795903,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22390425521260712,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24128372689651466,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16225 : CornerProof.Search := .done
def c16227 : Cut := ⟨16227,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16227 : AnnotatedLeaf := [⟨⟨6194435040832582,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1228141347387270,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18116219438795903,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨22390425521260712,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24128372689651466,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16227 : CornerProof.Search := .done
def c16230 : Cut := ⟨16230,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16230 : AnnotatedLeaf := [⟨⟨6194435040832582,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1228141347387270,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18116219438795903,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨22390425521260712,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24128372689651466,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t16230 : CornerProof.Search := .done
def c16236 : Cut := ⟨16236,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f16236 : AnnotatedLeaf := [⟨⟨6194435040832582,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1228141347387270,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18116219438795903,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22390425521260712,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24128372689651466,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16236 : CornerProof.Search := .done
def c16237 : Cut := ⟨16237,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f16237 : AnnotatedLeaf := [⟨⟨6194435040832582,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1228141347387270,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18116219438795903,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22390425521260712,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24128372689651466,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t16237 : CornerProof.Search := .done
def c16239 : Cut := ⟨16239,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16239 : AnnotatedLeaf := [⟨⟨6194435040832582,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1228141347387270,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18116219438795903,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨22390425521260712,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24128372689651466,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16239 : CornerProof.Search := .done
def c16240 : Cut := ⟨16240,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16240 : AnnotatedLeaf := [⟨⟨6194435040832582,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1228141347387270,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18116219438795903,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨22390425521260712,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24128372689651466,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16240 : CornerProof.Search := .done
def c16242 : Cut := ⟨16242,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f16242 : AnnotatedLeaf := [⟨⟨6194435040832582,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1228141347387270,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18116219438795903,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22390425521260712,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24128372689651466,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t16242 : CornerProof.Search := .done
def cuts : List Cut := [c16119,c16120,c16121,c16134,c16136,c16173,c16197,c16198,c16220,c16224,c16225,c16227,c16230,c16236,c16237,c16239,c16240,c16242]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16119,t16119,c16119.box),(f16120,t16120,c16120.box),(f16121,t16121,c16121.box),(f16134,t16134,c16134.box),(f16136,t16136,c16136.box),(f16173,t16173,c16173.box),(f16197,t16197,c16197.box),(f16198,t16198,c16198.box),(f16220,t16220,c16220.box),(f16224,t16224,c16224.box),(f16225,t16225,c16225.box),(f16227,t16227,c16227.box),(f16230,t16230,c16230.box),(f16236,t16236,c16236.box),(f16237,t16237,c16237.box),(f16239,t16239,c16239.box),(f16240,t16240,c16240.box),(f16242,t16242,c16242.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16119 : FifthStrict.CornerKernel.rawCheck f16119 t16119 c16119.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16119 : StrictCut c16119 := physical c16119 f16119 t16119 check16119
theorem check16120 : FifthStrict.CornerKernel.rawCheck f16120 t16120 c16120.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16120 : StrictCut c16120 := physical c16120 f16120 t16120 check16120
theorem check16121 : FifthStrict.CornerKernel.rawCheck f16121 t16121 c16121.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16121 : StrictCut c16121 := physical c16121 f16121 t16121 check16121
theorem check16134 : FifthStrict.CornerKernel.rawCheck f16134 t16134 c16134.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16134 : StrictCut c16134 := physical c16134 f16134 t16134 check16134
theorem check16136 : FifthStrict.CornerKernel.rawCheck f16136 t16136 c16136.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16136 : StrictCut c16136 := physical c16136 f16136 t16136 check16136
theorem check16173 : FifthStrict.CornerKernel.rawCheck f16173 t16173 c16173.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16173 : StrictCut c16173 := physical c16173 f16173 t16173 check16173
theorem check16197 : FifthStrict.CornerKernel.rawCheck f16197 t16197 c16197.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16197 : StrictCut c16197 := physical c16197 f16197 t16197 check16197
theorem check16198 : FifthStrict.CornerKernel.rawCheck f16198 t16198 c16198.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16198 : StrictCut c16198 := physical c16198 f16198 t16198 check16198
theorem check16220 : FifthStrict.CornerKernel.rawCheck f16220 t16220 c16220.box = true := check_of_batch batchCheckOK 8 rfl
theorem area16220 : StrictCut c16220 := physical c16220 f16220 t16220 check16220
theorem check16224 : FifthStrict.CornerKernel.rawCheck f16224 t16224 c16224.box = true := check_of_batch batchCheckOK 9 rfl
theorem area16224 : StrictCut c16224 := physical c16224 f16224 t16224 check16224
theorem check16225 : FifthStrict.CornerKernel.rawCheck f16225 t16225 c16225.box = true := check_of_batch batchCheckOK 10 rfl
theorem area16225 : StrictCut c16225 := physical c16225 f16225 t16225 check16225
theorem check16227 : FifthStrict.CornerKernel.rawCheck f16227 t16227 c16227.box = true := check_of_batch batchCheckOK 11 rfl
theorem area16227 : StrictCut c16227 := physical c16227 f16227 t16227 check16227
theorem check16230 : FifthStrict.CornerKernel.rawCheck f16230 t16230 c16230.box = true := check_of_batch batchCheckOK 12 rfl
theorem area16230 : StrictCut c16230 := physical c16230 f16230 t16230 check16230
theorem check16236 : FifthStrict.CornerKernel.rawCheck f16236 t16236 c16236.box = true := check_of_batch batchCheckOK 13 rfl
theorem area16236 : StrictCut c16236 := physical c16236 f16236 t16236 check16236
theorem check16237 : FifthStrict.CornerKernel.rawCheck f16237 t16237 c16237.box = true := check_of_batch batchCheckOK 14 rfl
theorem area16237 : StrictCut c16237 := physical c16237 f16237 t16237 check16237
theorem check16239 : FifthStrict.CornerKernel.rawCheck f16239 t16239 c16239.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16239 : StrictCut c16239 := physical c16239 f16239 t16239 check16239
theorem check16240 : FifthStrict.CornerKernel.rawCheck f16240 t16240 c16240.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16240 : StrictCut c16240 := physical c16240 f16240 t16240 check16240
theorem check16242 : FifthStrict.CornerKernel.rawCheck f16242 t16242 c16242.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16242 : StrictCut c16242 := physical c16242 f16242 t16242 check16242
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16119
  · exact area16120
  · exact area16121
  · exact area16134
  · exact area16136
  · exact area16173
  · exact area16197
  · exact area16198
  · exact area16220
  · exact area16224
  · exact area16225
  · exact area16227
  · exact area16230
  · exact area16236
  · exact area16237
  · exact area16239
  · exact area16240
  · exact area16242
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0638
