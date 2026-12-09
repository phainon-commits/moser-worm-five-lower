import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0690
def c31201 : Cut := ⟨31201,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-3767261088295421),(-4079545190056918,-1359848396685640),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f31201 : AnnotatedLeaf := [⟨⟨26755470812114145,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨8311438932630619,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2265953724328194,[2, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20576141649439062,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14148588919415913,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t31201 : CornerProof.Search := .done
def c31203 : Cut := ⟨31203,[(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f31203 : AnnotatedLeaf := [⟨⟨15980233326301000,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18112968920725602,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11358042531019790,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨5076907288550915,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21529441971330627,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31203 : CornerProof.Search := .done
def c31210 : Cut := ⟨31210,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f31210 : AnnotatedLeaf := [⟨⟨18777074728919194,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6457818865043851,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9374902302270202,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨27532344341132068,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9915453800562619,[2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t31210 : CornerProof.Search := .done
def c31221 : Cut := ⟨31221,[(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31221 : AnnotatedLeaf := [⟨⟨33561735591441545,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3794241469115853,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25636750030120991,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨190046283782699,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8874820663466845,[2, 7, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t31221 : CornerProof.Search := .done
def c31226 : Cut := ⟨31226,[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f31226 : AnnotatedLeaf := [⟨⟨7455517798142091,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29428613310403216,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13186740821685772,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16007218086654436,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5979504021042418,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31226 : CornerProof.Search := .done
def c31227 : Cut := ⟨31227,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31227 : AnnotatedLeaf := [⟨⟨19480740264483581,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨199562353566974,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨19154879251323303,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16859326140891372,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16363086027662703,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t31227 : CornerProof.Search := .done
def c31230 : Cut := ⟨31230,[(56593902016227524,58951981266903670),(334257733783343802,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31230 : AnnotatedLeaf := [⟨⟨3049161695365630,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18450861876978443,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25756678438239670,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨401200902990088,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24399691124354104,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t31230 : CornerProof.Search := .done
def c31251 : Cut := ⟨31251,[(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31251 : AnnotatedLeaf := [⟨⟨7814828803656936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12594036689825094,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25501451351404600,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9262141823431206,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16885135369610098,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31251 : CornerProof.Search := .done
def c31255 : Cut := ⟨31255,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31255 : AnnotatedLeaf := [⟨⟨15324067275351388,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18890258420897809,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2199143438611656,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25815420293302547,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9828704609764534,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31255 : CornerProof.Search := .done
def c31263 : Cut := ⟨31263,[(63668139768255964,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31263 : AnnotatedLeaf := [⟨⟨34248319730927719,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5616220112265464,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3596419738590896,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11744990790839104,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16851643665304751,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def t31263 : CornerProof.Search := .done
def c31264 : Cut := ⟨31264,[(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31264 : AnnotatedLeaf := [⟨⟨19110521389111447,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11340789974753239,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16289012046044886,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23406647383112262,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1910623244906100,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31264 : CornerProof.Search := .done
def c31270 : Cut := ⟨31270,[(63668139768255964,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2039772595028458,2379734694199868),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31270 : AnnotatedLeaf := [⟨⟨34248319730927719,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5616220112265464,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3596419738590896,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11744990790839104,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16851643665304751,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def t31270 : CornerProof.Search := .done
def c31279 : Cut := ⟨31279,[(64847179393594037,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-5112711476972357),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31279 : AnnotatedLeaf := [⟨⟨34339568496043362,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2279184869953798,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨21561140157476064,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨8936229225969878,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4941471288484832,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31279 : CornerProof.Search := .done
def c31284 : Cut := ⟨31284,[(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,14148475504056880),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]⟩
def f31284 : AnnotatedLeaf := [⟨⟨12088682816257898,[0, 7, 3, 1, 11, 4, 6]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3686819665248773,[0, 2, 1, 11, 5, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25279975588216640,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29186584822396743,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1815531145807879,[0, 9, 2, 10, 1, 11, 5, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t31284 : CornerProof.Search := .done
def c31296 : Cut := ⟨31296,[(58362461454234633,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31296 : AnnotatedLeaf := [⟨⟨1369111077509152,[0, 9, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19455094068952594,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30523158610702493,[0, 2, 10, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10685159493848699,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10025070786914995,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t31296 : CornerProof.Search := .done
def c31298 : Cut := ⟨31298,[(58951981266903670,60131020892241743),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f31298 : AnnotatedLeaf := [⟨⟨38883620569304784,[2, 10, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨658662109368190,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6843789530456925,[0, 6, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1657977575073942,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨24013544253724093,[0, 9, 7, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t31298 : CornerProof.Search := .done
def c31302 : Cut := ⟨31302,[(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(118729297696293,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31302 : AnnotatedLeaf := [⟨⟨979720124582393,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21868648966451871,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7823121055278461,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨9632858698468097,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨31753245193147112,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t31302 : CornerProof.Search := .done
def c31315 : Cut := ⟨31315,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31315 : AnnotatedLeaf := [⟨⟨10236171775011177,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨4163376594480499,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨14324447711275033,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1939336538776838,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41394261418384388,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t31315 : CornerProof.Search := .done
def cuts : List Cut := [c31201,c31203,c31210,c31221,c31226,c31227,c31230,c31251,c31255,c31263,c31264,c31270,c31279,c31284,c31296,c31298,c31302,c31315]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31201,t31201,c31201.box),(f31203,t31203,c31203.box),(f31210,t31210,c31210.box),(f31221,t31221,c31221.box),(f31226,t31226,c31226.box),(f31227,t31227,c31227.box),(f31230,t31230,c31230.box),(f31251,t31251,c31251.box),(f31255,t31255,c31255.box),(f31263,t31263,c31263.box),(f31264,t31264,c31264.box),(f31270,t31270,c31270.box),(f31279,t31279,c31279.box),(f31284,t31284,c31284.box),(f31296,t31296,c31296.box),(f31298,t31298,c31298.box),(f31302,t31302,c31302.box),(f31315,t31315,c31315.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31201 : FifthStrict.CornerKernel.rawCheck f31201 t31201 c31201.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31201 : StrictCut c31201 := physical c31201 f31201 t31201 check31201
theorem check31203 : FifthStrict.CornerKernel.rawCheck f31203 t31203 c31203.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31203 : StrictCut c31203 := physical c31203 f31203 t31203 check31203
theorem check31210 : FifthStrict.CornerKernel.rawCheck f31210 t31210 c31210.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31210 : StrictCut c31210 := physical c31210 f31210 t31210 check31210
theorem check31221 : FifthStrict.CornerKernel.rawCheck f31221 t31221 c31221.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31221 : StrictCut c31221 := physical c31221 f31221 t31221 check31221
theorem check31226 : FifthStrict.CornerKernel.rawCheck f31226 t31226 c31226.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31226 : StrictCut c31226 := physical c31226 f31226 t31226 check31226
theorem check31227 : FifthStrict.CornerKernel.rawCheck f31227 t31227 c31227.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31227 : StrictCut c31227 := physical c31227 f31227 t31227 check31227
theorem check31230 : FifthStrict.CornerKernel.rawCheck f31230 t31230 c31230.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31230 : StrictCut c31230 := physical c31230 f31230 t31230 check31230
theorem check31251 : FifthStrict.CornerKernel.rawCheck f31251 t31251 c31251.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31251 : StrictCut c31251 := physical c31251 f31251 t31251 check31251
theorem check31255 : FifthStrict.CornerKernel.rawCheck f31255 t31255 c31255.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31255 : StrictCut c31255 := physical c31255 f31255 t31255 check31255
theorem check31263 : FifthStrict.CornerKernel.rawCheck f31263 t31263 c31263.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31263 : StrictCut c31263 := physical c31263 f31263 t31263 check31263
theorem check31264 : FifthStrict.CornerKernel.rawCheck f31264 t31264 c31264.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31264 : StrictCut c31264 := physical c31264 f31264 t31264 check31264
theorem check31270 : FifthStrict.CornerKernel.rawCheck f31270 t31270 c31270.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31270 : StrictCut c31270 := physical c31270 f31270 t31270 check31270
theorem check31279 : FifthStrict.CornerKernel.rawCheck f31279 t31279 c31279.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31279 : StrictCut c31279 := physical c31279 f31279 t31279 check31279
theorem check31284 : FifthStrict.CornerKernel.rawCheck f31284 t31284 c31284.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31284 : StrictCut c31284 := physical c31284 f31284 t31284 check31284
theorem check31296 : FifthStrict.CornerKernel.rawCheck f31296 t31296 c31296.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31296 : StrictCut c31296 := physical c31296 f31296 t31296 check31296
theorem check31298 : FifthStrict.CornerKernel.rawCheck f31298 t31298 c31298.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31298 : StrictCut c31298 := physical c31298 f31298 t31298 check31298
theorem check31302 : FifthStrict.CornerKernel.rawCheck f31302 t31302 c31302.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31302 : StrictCut c31302 := physical c31302 f31302 t31302 check31302
theorem check31315 : FifthStrict.CornerKernel.rawCheck f31315 t31315 c31315.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31315 : StrictCut c31315 := physical c31315 f31315 t31315 check31315
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31201
  · exact area31203
  · exact area31210
  · exact area31221
  · exact area31226
  · exact area31227
  · exact area31230
  · exact area31251
  · exact area31255
  · exact area31263
  · exact area31264
  · exact area31270
  · exact area31279
  · exact area31284
  · exact area31296
  · exact area31298
  · exact area31302
  · exact area31315
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0690
