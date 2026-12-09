import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0701
def c33186 : Cut := ⟨33186,[(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-11294864294706738,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f33186 : AnnotatedLeaf := [⟨⟨1887460693501201,[7, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3677210496853439,[0, 9, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27208970999497244,[7, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25371107403857160,[7, 10, 1, 3, 5, 12, 0, 2]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13912844444218889,[7, 2, 1, 3, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t33186 : CornerProof.Search := .done
def c33187 : Cut := ⟨33187,[(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2039772595028460,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]⟩
def f33187 : AnnotatedLeaf := [⟨⟨8422490485148630,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31509360294384313,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8213197546359391,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11721218967123554,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12191326744912046,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t33187 : CornerProof.Search := .done
def c33188 : Cut := ⟨33188,[(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-6248802849627734,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33188 : AnnotatedLeaf := [⟨⟨8422490485148630,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31509360294384313,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8213197546359391,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11721218967123554,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12191326744912046,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t33188 : CornerProof.Search := .done
def c33191 : Cut := ⟨33191,[(62489100142917890,63668139768255964),(337794852659358022,338236992518859799),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33191 : AnnotatedLeaf := [⟨⟨3404792006791846,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8656790957154704,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8987060526301677,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15739364661347928,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35269585886331778,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t33191 : CornerProof.Search := .done
def c33216 : Cut := ⟨33216,[(56593902016227524,61310060517579817),(321877817717294032,323646377155301142),(3537118876014220,7074237752028440),(6799241983428195,10878787173485113),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33216 : AnnotatedLeaf := [⟨⟨18660487271264671,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨7049387500152074,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28916134556600161,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5654817036281122,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11776767673629904,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t33216 : CornerProof.Search := .done
def c33218 : Cut := ⟨33218,[(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f33218 : AnnotatedLeaf := [⟨⟨18452433381046816,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18100776397413445,[0, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13074720158052003,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7486901402361400,[0, 2, 10, 1, 11, 4, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14942762699054270,[0, 9, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33218 : CornerProof.Search := .done
def c33240 : Cut := ⟨33240,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f33240 : AnnotatedLeaf := [⟨⟨30185064390825906,[0, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13688613519732824,[0, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2635903608702053,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22637203712608160,[0, 9, 2, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2910808806058990,[0, 9, 2, 7, 1, 11, 3, 4, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33240 : CornerProof.Search := .done
def c33241 : Cut := ⟨33241,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-7534522176590841,-6458161865649292),(1359848396685639,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f33241 : AnnotatedLeaf := [⟨⟨25162992678369450,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10300611594558775,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23750536509457397,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨382471332859780,[0, 9, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12460981922682532,[0, 9, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33241 : CornerProof.Search := .done
def c33244 : Cut := ⟨33244,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(6119317785085375,6799241983428195),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f33244 : AnnotatedLeaf := [⟨⟨9057168313902533,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13958251969447453,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16875373528058133,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨21878365356547133,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10288434869972681,[0, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33244 : CornerProof.Search := .done
def c33304 : Cut := ⟨33304,[(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]⟩
def f33304 : AnnotatedLeaf := [⟨⟨18030514280476674,[0, 9, 2, 10, 3, 1, 5, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20229550715760221,[0, 2, 10, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2170111003798321,[0, 9, 2, 3, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨25050678765378626,[0, 9, 7, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6576739272514092,[0, 9, 7, 3, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t33304 : CornerProof.Search := .done
def c33336 : Cut := ⟨33336,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]⟩
def f33336 : AnnotatedLeaf := [⟨⟨15192597762683624,[0, 6, 2, 1, 9, 8, 5, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10403212240981559,[2, 1, 9, 5, 11, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨16332482319146753,[0, 2, 7, 1, 9, 8, 4]⟩,.terminal⟩,⟨⟨20363583657106333,[2, 7, 1, 9, 4, 11, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9765718058009664,[4, 0, 6, 2, 12, 1, 9, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t33336 : CornerProof.Search := .done
def c33342 : Cut := ⟨33342,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f33342 : AnnotatedLeaf := [⟨⟨7823358196820440,[2, 1, 9, 10, 11, 0, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10248234226489298,[2, 7, 1, 5, 11, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨16615383747988984,[11, 0, 6, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5794885475530625,[2, 1, 8, 10, 11, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31575732391098587,[2, 7, 1, 8, 4, 11, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t33342 : CornerProof.Search := .done
def c33403 : Cut := ⟨33403,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(-8159090380113836,-2719696793371279),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f33403 : AnnotatedLeaf := [⟨⟨9354030541301642,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11805961459343168,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨27918326563678502,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13194554242780086,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9784721230824535,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33403 : CornerProof.Search := .done
def c33412 : Cut := ⟨33412,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f33412 : AnnotatedLeaf := [⟨⟨17019088563295208,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨958829474190464,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26584656340063013,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4288154262380370,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23206865397998879,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t33412 : CornerProof.Search := .done
def c33424 : Cut := ⟨33424,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33424 : AnnotatedLeaf := [⟨⟨17057777527532358,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10250641238360540,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨15600656819243866,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19053441489507982,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10095076963283186,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33424 : CornerProof.Search := .done
def c33428 : Cut := ⟨33428,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f33428 : AnnotatedLeaf := [⟨⟨16149886646472387,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22420335669406708,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨5829626891574508,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨8293153533821399,[9, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨19364591296652931,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t33428 : CornerProof.Search := .done
def c33430 : Cut := ⟨33430,[(63668139768255964,66026219018932111),(343100530973379353,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12218659223519603,-10763603109415486),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f33430 : AnnotatedLeaf := [⟨⟨9354030541301642,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11805961459343168,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27918326563678502,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13194554242780086,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9784721230824535,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33430 : CornerProof.Search := .done
def c33454 : Cut := ⟨33454,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8159090380113836,-2719696793371279),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]⟩
def f33454 : AnnotatedLeaf := [⟨⟨4712603836511614,[9, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6570715906164844,[9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15473173259921078,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12427110254225798,[9, 6, 2, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32873990781104600,[9, 6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t33454 : CornerProof.Search := .done
def cuts : List Cut := [c33186,c33187,c33188,c33191,c33216,c33218,c33240,c33241,c33244,c33304,c33336,c33342,c33403,c33412,c33424,c33428,c33430,c33454]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33186,t33186,c33186.box),(f33187,t33187,c33187.box),(f33188,t33188,c33188.box),(f33191,t33191,c33191.box),(f33216,t33216,c33216.box),(f33218,t33218,c33218.box),(f33240,t33240,c33240.box),(f33241,t33241,c33241.box),(f33244,t33244,c33244.box),(f33304,t33304,c33304.box),(f33336,t33336,c33336.box),(f33342,t33342,c33342.box),(f33403,t33403,c33403.box),(f33412,t33412,c33412.box),(f33424,t33424,c33424.box),(f33428,t33428,c33428.box),(f33430,t33430,c33430.box),(f33454,t33454,c33454.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33186 : FifthStrict.CornerKernel.rawCheck f33186 t33186 c33186.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33186 : StrictCut c33186 := physical c33186 f33186 t33186 check33186
theorem check33187 : FifthStrict.CornerKernel.rawCheck f33187 t33187 c33187.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33187 : StrictCut c33187 := physical c33187 f33187 t33187 check33187
theorem check33188 : FifthStrict.CornerKernel.rawCheck f33188 t33188 c33188.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33188 : StrictCut c33188 := physical c33188 f33188 t33188 check33188
theorem check33191 : FifthStrict.CornerKernel.rawCheck f33191 t33191 c33191.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33191 : StrictCut c33191 := physical c33191 f33191 t33191 check33191
theorem check33216 : FifthStrict.CornerKernel.rawCheck f33216 t33216 c33216.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33216 : StrictCut c33216 := physical c33216 f33216 t33216 check33216
theorem check33218 : FifthStrict.CornerKernel.rawCheck f33218 t33218 c33218.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33218 : StrictCut c33218 := physical c33218 f33218 t33218 check33218
theorem check33240 : FifthStrict.CornerKernel.rawCheck f33240 t33240 c33240.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33240 : StrictCut c33240 := physical c33240 f33240 t33240 check33240
theorem check33241 : FifthStrict.CornerKernel.rawCheck f33241 t33241 c33241.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33241 : StrictCut c33241 := physical c33241 f33241 t33241 check33241
theorem check33244 : FifthStrict.CornerKernel.rawCheck f33244 t33244 c33244.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33244 : StrictCut c33244 := physical c33244 f33244 t33244 check33244
theorem check33304 : FifthStrict.CornerKernel.rawCheck f33304 t33304 c33304.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33304 : StrictCut c33304 := physical c33304 f33304 t33304 check33304
theorem check33336 : FifthStrict.CornerKernel.rawCheck f33336 t33336 c33336.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33336 : StrictCut c33336 := physical c33336 f33336 t33336 check33336
theorem check33342 : FifthStrict.CornerKernel.rawCheck f33342 t33342 c33342.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33342 : StrictCut c33342 := physical c33342 f33342 t33342 check33342
theorem check33403 : FifthStrict.CornerKernel.rawCheck f33403 t33403 c33403.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33403 : StrictCut c33403 := physical c33403 f33403 t33403 check33403
theorem check33412 : FifthStrict.CornerKernel.rawCheck f33412 t33412 c33412.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33412 : StrictCut c33412 := physical c33412 f33412 t33412 check33412
theorem check33424 : FifthStrict.CornerKernel.rawCheck f33424 t33424 c33424.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33424 : StrictCut c33424 := physical c33424 f33424 t33424 check33424
theorem check33428 : FifthStrict.CornerKernel.rawCheck f33428 t33428 c33428.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33428 : StrictCut c33428 := physical c33428 f33428 t33428 check33428
theorem check33430 : FifthStrict.CornerKernel.rawCheck f33430 t33430 c33430.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33430 : StrictCut c33430 := physical c33430 f33430 t33430 check33430
theorem check33454 : FifthStrict.CornerKernel.rawCheck f33454 t33454 c33454.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33454 : StrictCut c33454 := physical c33454 f33454 t33454 check33454
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33186
  · exact area33187
  · exact area33188
  · exact area33191
  · exact area33216
  · exact area33218
  · exact area33240
  · exact area33241
  · exact area33244
  · exact area33304
  · exact area33336
  · exact area33342
  · exact area33403
  · exact area33412
  · exact area33424
  · exact area33428
  · exact area33430
  · exact area33454
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0701
