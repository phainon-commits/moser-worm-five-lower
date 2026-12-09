import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0674
def c28201 : Cut := ⟨28201,[(61310060517579817,63668139768255964),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-5381801554707744,-4843621399236970),(2163372175433783,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,0)]⟩
def f28201 : AnnotatedLeaf := [⟨⟨21947865792635709,[7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2120006836597854,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2590531108690626,[0, 9, 2, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16046386160861643,[0, 9, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨29352804139142102,[0, 9, 7, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t28201 : CornerProof.Search := .done
def c28212 : Cut := ⟨28212,[(61310060517579817,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(6799241983428195,10878787173485113),(-11301783264886261,-10763603109415486),(1359848396685639,5439393586742556),(-2152720621883098,0)]⟩
def f28212 : AnnotatedLeaf := [⟨⟨24728986378043104,[7, 10, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨25962041258249030,[7, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19732507047842137,[7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1270146454642264,[7, 10, 11, 5, 0, 9, 2]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨363912899151398,[7, 2, 10, 11, 5, 0, 9]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t28212 : CornerProof.Search := .done
def c28219 : Cut := ⟨28219,[(64847179393594037,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,10611356628042660),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-10763603109415486,-9158212516294098),(0,5439393586742556),(-2152720621883098,0)]⟩
def f28219 : AnnotatedLeaf := [⟨⟨3004692576184221,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7019044774928031,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15344446315866819,[7, 1, 3, 5, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨30312090718315168,[7, 10, 11, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨16377319652633695,[2, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t28219 : CornerProof.Search := .done
def c28225 : Cut := ⟨28225,[(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28225 : AnnotatedLeaf := [⟨⟨11407120010212258,[0, 9, 6, 2, 8, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8563895892188076,[0, 6, 2, 8, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1478106978148880,[2, 7, 8, 1, 5, 0, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10764222372378647,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨39844248785000073,[2, 7, 1, 3, 5, 0, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t28225 : CornerProof.Search := .done
def c28228 : Cut := ⟨28228,[(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,4079545190056917),(-2152720621883098,0)]⟩
def f28228 : AnnotatedLeaf := [⟨⟨416888489313603,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11291908264734611,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23452519679776499,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6080546560028774,[2, 7, 1, 3, 5, 0, 9]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨30815731044074447,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28228 : CornerProof.Search := .done
def c28234 : Cut := ⟨28234,[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f28234 : AnnotatedLeaf := [⟨⟨20795465674831454,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10373810941174234,[0, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18539427721695272,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13779755941528281,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8569133758698693,[0, 9, 2, 7, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t28234 : CornerProof.Search := .done
def c28247 : Cut := ⟨28247,[(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28247 : AnnotatedLeaf := [⟨⟨1054215931429782,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3321076430787304,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16692209320966807,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26002322560142184,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24987769794601856,[0, 9, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t28247 : CornerProof.Search := .done
def c28251 : Cut := ⟨28251,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12842485594111978,-11839963420357035),(4079545190056917,4419507289228326),(-2152720621883098,-1076360310941549)]⟩
def f28251 : AnnotatedLeaf := [⟨⟨24811561475989761,[2, 10, 1, 11, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨22790246809955172,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11377578713877295,[7, 10, 1, 11, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨8053309912177060,[7, 10, 1, 11, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨5024897125928645,[2, 10, 3, 4, 0]⟩,.terminal⟩]
def t28251 : CornerProof.Search := .done
def c28287 : Cut := ⟨28287,[(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f28287 : AnnotatedLeaf := [⟨⟨740957863198471,[0, 7, 10, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23659922283514852,[0, 9, 7, 10, 1, 4, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10850565168261812,[0, 9, 2, 10, 1, 11, 4, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17654565510941099,[2, 1, 11, 5, 4, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨19151583212011699,[0, 9, 7, 3, 1, 11, 4, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t28287 : CornerProof.Search := .done
def c28330 : Cut := ⟨28330,[(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(219301370312881648,226375608064910089),(-21757574346970227,-20397725950284588),(-3229080932824647,-2152720621883098),(-21757574346970227,-13598483966856393),(-8421285987251674,-2322126584314384),(-5439393586742557,0),(0,4305441243766194)]⟩
def f28330 : AnnotatedLeaf := [⟨⟨4658295757213176,[4, 6, 2, 1, 9, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6077061506650738,[4, 0, 6, 2, 7, 12, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1767075369945803,[4, 0, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46749637884177659,[4, 0, 6, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12805523519940557,[4, 0, 6, 2, 1, 3]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t28330 : CornerProof.Search := .done
def c28342 : Cut := ⟨28342,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f28342 : AnnotatedLeaf := [⟨⟨11058706194771346,[2, 10, 1, 4, 12, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨34759679833724794,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17325584763921088,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2732226239880187,[9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6181397005630518,[2, 7, 1, 8, 4, 12, 9]⟩,(.rotate 6 .terminal)⟩]
def t28342 : CornerProof.Search := .done
def c28347 : Cut := ⟨28347,[(58951981266903670,61310060517579817),(339563412097365133,353711887601422013),(3537118876014220,5305678314021330),(-5439393586742557,0),(-12916323731298583,-11839963420357035),(-8159090380113836,-2719696793371279),(-12685716371947121,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]⟩
def f28347 : AnnotatedLeaf := [⟨⟨6074928667847748,[0, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30863730151488316,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5780836550536239,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18853420921500958,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10484677746554673,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t28347 : CornerProof.Search := .done
def c28412 : Cut := ⟨28412,[(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-17678029156913310,-16998104958570491),(-10763603109415486,-10225422953944712),(-5439393586742557,-1359848396685640),(-3229080932824647,-1284335821157577)]⟩
def f28412 : AnnotatedLeaf := [⟨⟨795413011992032,[0, 6, 2, 10, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨6485774407742219,[4, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18033891890109094,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28757592818595701,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨17984921909488888,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t28412 : CornerProof.Search := .done
def c28413 : Cut := ⟨28413,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-9687242798473938,-9149062643003164),(-17678029156913310,-16318180760227671),(-10763603109415486,-8849445725841577),(-5439393586742557,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f28413 : AnnotatedLeaf := [⟨⟨16719096459260556,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9408387115306559,[2, 7, 10, 1, 12, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8753660430778088,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13924503146761443,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨23251946885821288,[4, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t28413 : CornerProof.Search := .done
def c28422 : Cut := ⟨28422,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f28422 : AnnotatedLeaf := [⟨⟨11369663680197808,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1494901441591300,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14819246183040472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨511818749383126,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43861963983715227,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t28422 : CornerProof.Search := .done
def c28427 : Cut := ⟨28427,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f28427 : AnnotatedLeaf := [⟨⟨16965830002961499,[6, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨5537826272273172,[4, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨31994545579228880,[2, 7, 1, 11, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13774059486715147,[4, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3785332696749235,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28427 : CornerProof.Search := .done
def c28429 : Cut := ⟨28429,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f28429 : AnnotatedLeaf := [⟨⟨10818630622497120,[4, 0, 9, 6, 2, 1, 11, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12559404394132026,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30987424248401248,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.rotate 7 .terminal)⟩,⟨⟨11946321594024841,[6, 2, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5745813178872699,[6, 2, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t28429 : CornerProof.Search := .done
def c28432 : Cut := ⟨28432,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-18357953355256130,-18017991256084720),(-8610882487532389,-8072702332061615),(-17848010206499015,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f28432 : AnnotatedLeaf := [⟨⟨10818630622497120,[4, 0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12559404394132026,[4, 0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨30987424248401248,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.rotate 7 .terminal)⟩,⟨⟨11946321594024841,[6, 2, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5745813178872699,[6, 2, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t28432 : CornerProof.Search := .done
def cuts : List Cut := [c28201,c28212,c28219,c28225,c28228,c28234,c28247,c28251,c28287,c28330,c28342,c28347,c28412,c28413,c28422,c28427,c28429,c28432]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28201,t28201,c28201.box),(f28212,t28212,c28212.box),(f28219,t28219,c28219.box),(f28225,t28225,c28225.box),(f28228,t28228,c28228.box),(f28234,t28234,c28234.box),(f28247,t28247,c28247.box),(f28251,t28251,c28251.box),(f28287,t28287,c28287.box),(f28330,t28330,c28330.box),(f28342,t28342,c28342.box),(f28347,t28347,c28347.box),(f28412,t28412,c28412.box),(f28413,t28413,c28413.box),(f28422,t28422,c28422.box),(f28427,t28427,c28427.box),(f28429,t28429,c28429.box),(f28432,t28432,c28432.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28201 : FifthStrict.CornerKernel.rawCheck f28201 t28201 c28201.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28201 : StrictCut c28201 := physical c28201 f28201 t28201 check28201
theorem check28212 : FifthStrict.CornerKernel.rawCheck f28212 t28212 c28212.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28212 : StrictCut c28212 := physical c28212 f28212 t28212 check28212
theorem check28219 : FifthStrict.CornerKernel.rawCheck f28219 t28219 c28219.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28219 : StrictCut c28219 := physical c28219 f28219 t28219 check28219
theorem check28225 : FifthStrict.CornerKernel.rawCheck f28225 t28225 c28225.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28225 : StrictCut c28225 := physical c28225 f28225 t28225 check28225
theorem check28228 : FifthStrict.CornerKernel.rawCheck f28228 t28228 c28228.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28228 : StrictCut c28228 := physical c28228 f28228 t28228 check28228
theorem check28234 : FifthStrict.CornerKernel.rawCheck f28234 t28234 c28234.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28234 : StrictCut c28234 := physical c28234 f28234 t28234 check28234
theorem check28247 : FifthStrict.CornerKernel.rawCheck f28247 t28247 c28247.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28247 : StrictCut c28247 := physical c28247 f28247 t28247 check28247
theorem check28251 : FifthStrict.CornerKernel.rawCheck f28251 t28251 c28251.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28251 : StrictCut c28251 := physical c28251 f28251 t28251 check28251
theorem check28287 : FifthStrict.CornerKernel.rawCheck f28287 t28287 c28287.box = true := check_of_batch batchCheckOK 8 rfl
theorem area28287 : StrictCut c28287 := physical c28287 f28287 t28287 check28287
theorem check28330 : FifthStrict.CornerKernel.rawCheck f28330 t28330 c28330.box = true := check_of_batch batchCheckOK 9 rfl
theorem area28330 : StrictCut c28330 := physical c28330 f28330 t28330 check28330
theorem check28342 : FifthStrict.CornerKernel.rawCheck f28342 t28342 c28342.box = true := check_of_batch batchCheckOK 10 rfl
theorem area28342 : StrictCut c28342 := physical c28342 f28342 t28342 check28342
theorem check28347 : FifthStrict.CornerKernel.rawCheck f28347 t28347 c28347.box = true := check_of_batch batchCheckOK 11 rfl
theorem area28347 : StrictCut c28347 := physical c28347 f28347 t28347 check28347
theorem check28412 : FifthStrict.CornerKernel.rawCheck f28412 t28412 c28412.box = true := check_of_batch batchCheckOK 12 rfl
theorem area28412 : StrictCut c28412 := physical c28412 f28412 t28412 check28412
theorem check28413 : FifthStrict.CornerKernel.rawCheck f28413 t28413 c28413.box = true := check_of_batch batchCheckOK 13 rfl
theorem area28413 : StrictCut c28413 := physical c28413 f28413 t28413 check28413
theorem check28422 : FifthStrict.CornerKernel.rawCheck f28422 t28422 c28422.box = true := check_of_batch batchCheckOK 14 rfl
theorem area28422 : StrictCut c28422 := physical c28422 f28422 t28422 check28422
theorem check28427 : FifthStrict.CornerKernel.rawCheck f28427 t28427 c28427.box = true := check_of_batch batchCheckOK 15 rfl
theorem area28427 : StrictCut c28427 := physical c28427 f28427 t28427 check28427
theorem check28429 : FifthStrict.CornerKernel.rawCheck f28429 t28429 c28429.box = true := check_of_batch batchCheckOK 16 rfl
theorem area28429 : StrictCut c28429 := physical c28429 f28429 t28429 check28429
theorem check28432 : FifthStrict.CornerKernel.rawCheck f28432 t28432 c28432.box = true := check_of_batch batchCheckOK 17 rfl
theorem area28432 : StrictCut c28432 := physical c28432 f28432 t28432 check28432
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28201
  · exact area28212
  · exact area28219
  · exact area28225
  · exact area28228
  · exact area28234
  · exact area28247
  · exact area28251
  · exact area28287
  · exact area28330
  · exact area28342
  · exact area28347
  · exact area28412
  · exact area28413
  · exact area28422
  · exact area28427
  · exact area28429
  · exact area28432
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0674
