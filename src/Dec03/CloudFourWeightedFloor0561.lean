import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0561
def c31287 : Cut := ⟨31287,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f31287 : AnnotatedLeaf := [⟨⟨1089045906256737,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨27510404056258962,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨17023207320331910,[0, 2, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨26434936755080325,[0, 2, 1, 3, 4]⟩,.terminal⟩]
def t31287 : CornerProof.Search := .done
def c31288 : Cut := ⟨31288,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31288 : AnnotatedLeaf := [⟨⟨1341201080298925,[0, 9, 7, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨207919233235085,[0, 7, 8, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10791071320147555,[0, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨59717402404246369,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t31288 : CornerProof.Search := .done
def c31295 : Cut := ⟨31295,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5413759818239505,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f31295 : AnnotatedLeaf := [⟨⟨5455765354882584,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨51665625041424586,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5080314017324618,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9855889624296145,[0, 2, 1, 5, 12]⟩,.terminal⟩]
def t31295 : CornerProof.Search := .done
def c31309 : Cut := ⟨31309,[(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-5381801554707744,-4843621399236970),(-339962099171410,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31309 : AnnotatedLeaf := [⟨⟨14099179819867049,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21785528132042990,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24152613392465591,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12020272693552304,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩]
def t31309 : CornerProof.Search := .done
def c31314 : Cut := ⟨31314,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-2921929673630454),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31314 : AnnotatedLeaf := [⟨⟨3524624001849702,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27493527158928962,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30230173123397060,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10809269753752210,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31314 : CornerProof.Search := .done
def c31316 : Cut := ⟨31316,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31316 : AnnotatedLeaf := [⟨⟨28664286160651928,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17021417265580820,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2338335723920434,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24033554887774752,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t31316 : CornerProof.Search := .done
def c31317 : Cut := ⟨31317,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31317 : AnnotatedLeaf := [⟨⟨9309874440308734,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12614999121215892,[0, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27754802230302966,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22377918246100342,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31317 : CornerProof.Search := .done
def c31326 : Cut := ⟨31326,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f31326 : AnnotatedLeaf := [⟨⟨28928134264593838,[9, 2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨10164645688023044,[9, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨23379869867825693,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9584944217485359,[9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31326 : CornerProof.Search := .done
def c31327 : Cut := ⟨31327,[(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f31327 : AnnotatedLeaf := [⟨⟨19513318891323155,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6655115878626843,[0, 6, 7, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨35286103864785875,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10603055403192062,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def t31327 : CornerProof.Search := .done
def c31330 : Cut := ⟨31330,[(63668139768255964,64847179393594037),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f31330 : AnnotatedLeaf := [⟨⟨21690389770153911,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16553192767576695,[0, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7522775051857625,[0, 9, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26291236448339703,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31330 : CornerProof.Search := .done
def c31331 : Cut := ⟨31331,[(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,10611356628042660),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31331 : AnnotatedLeaf := [⟨⟨1821736241403267,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9318949157529089,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19817007278720665,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41099901360274913,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31331 : CornerProof.Search := .done
def c31336 : Cut := ⟨31336,[(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,4421398595017775),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]⟩
def f31336 : AnnotatedLeaf := [⟨⟨9391418128371379,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8703142580980353,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10190253731965025,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨43772779596611176,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t31336 : CornerProof.Search := .done
def c31340 : Cut := ⟨31340,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-5381801554707744,-4305441243766195),(679924198342819,1359848396685639),(-1614540466412324,-1076360310941549)]⟩
def f31340 : AnnotatedLeaf := [⟨⟨831999966302414,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨19714271504594788,[0, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨27710157046709166,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23801165520321567,[0, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31340 : CornerProof.Search := .done
def c31342 : Cut := ⟨31342,[(66026219018932111,68384298269608258),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,10878787173485113),(-8100648428757344,-4305441243766195),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31342 : AnnotatedLeaf := [⟨⟨27862979269813158,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16288341062018217,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13860415699084862,[0, 9, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14045858007011697,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31342 : CornerProof.Search := .done
def c31353 : Cut := ⟨31353,[(61310060517579817,62489100142917890),(334257733783343802,335142013502347357),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(-5381801554707744,-4843621399236970),(0,339962099171409),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31353 : AnnotatedLeaf := [⟨⟨3822751340604584,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨41728378790661275,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24590842026462563,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1915621880199512,[0, 9, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t31353 : CornerProof.Search := .done
def c31354 : Cut := ⟨31354,[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f31354 : AnnotatedLeaf := [⟨⟨5215347791904188,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7633418414161728,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23147230268149580,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36061597563712438,[0, 9, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t31354 : CornerProof.Search := .done
def c31365 : Cut := ⟨31365,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f31365 : AnnotatedLeaf := [⟨⟨5215347791904188,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7633418414161728,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23147230268149580,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36061597563712438,[0, 9, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t31365 : CornerProof.Search := .done
def c31368 : Cut := ⟨31368,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31368 : AnnotatedLeaf := [⟨⟨7228098259522769,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31511022694586466,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15780799635636382,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17537673448182317,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31368 : CornerProof.Search := .done
def cuts : List Cut := [c31287,c31288,c31295,c31309,c31314,c31316,c31317,c31326,c31327,c31330,c31331,c31336,c31340,c31342,c31353,c31354,c31365,c31368]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31287,t31287,c31287.box),(f31288,t31288,c31288.box),(f31295,t31295,c31295.box),(f31309,t31309,c31309.box),(f31314,t31314,c31314.box),(f31316,t31316,c31316.box),(f31317,t31317,c31317.box),(f31326,t31326,c31326.box),(f31327,t31327,c31327.box),(f31330,t31330,c31330.box),(f31331,t31331,c31331.box),(f31336,t31336,c31336.box),(f31340,t31340,c31340.box),(f31342,t31342,c31342.box),(f31353,t31353,c31353.box),(f31354,t31354,c31354.box),(f31365,t31365,c31365.box),(f31368,t31368,c31368.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31287 : FifthStrict.CornerKernel.rawCheck f31287 t31287 c31287.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31287 : StrictCut c31287 := physical c31287 f31287 t31287 check31287
theorem check31288 : FifthStrict.CornerKernel.rawCheck f31288 t31288 c31288.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31288 : StrictCut c31288 := physical c31288 f31288 t31288 check31288
theorem check31295 : FifthStrict.CornerKernel.rawCheck f31295 t31295 c31295.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31295 : StrictCut c31295 := physical c31295 f31295 t31295 check31295
theorem check31309 : FifthStrict.CornerKernel.rawCheck f31309 t31309 c31309.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31309 : StrictCut c31309 := physical c31309 f31309 t31309 check31309
theorem check31314 : FifthStrict.CornerKernel.rawCheck f31314 t31314 c31314.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31314 : StrictCut c31314 := physical c31314 f31314 t31314 check31314
theorem check31316 : FifthStrict.CornerKernel.rawCheck f31316 t31316 c31316.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31316 : StrictCut c31316 := physical c31316 f31316 t31316 check31316
theorem check31317 : FifthStrict.CornerKernel.rawCheck f31317 t31317 c31317.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31317 : StrictCut c31317 := physical c31317 f31317 t31317 check31317
theorem check31326 : FifthStrict.CornerKernel.rawCheck f31326 t31326 c31326.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31326 : StrictCut c31326 := physical c31326 f31326 t31326 check31326
theorem check31327 : FifthStrict.CornerKernel.rawCheck f31327 t31327 c31327.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31327 : StrictCut c31327 := physical c31327 f31327 t31327 check31327
theorem check31330 : FifthStrict.CornerKernel.rawCheck f31330 t31330 c31330.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31330 : StrictCut c31330 := physical c31330 f31330 t31330 check31330
theorem check31331 : FifthStrict.CornerKernel.rawCheck f31331 t31331 c31331.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31331 : StrictCut c31331 := physical c31331 f31331 t31331 check31331
theorem check31336 : FifthStrict.CornerKernel.rawCheck f31336 t31336 c31336.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31336 : StrictCut c31336 := physical c31336 f31336 t31336 check31336
theorem check31340 : FifthStrict.CornerKernel.rawCheck f31340 t31340 c31340.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31340 : StrictCut c31340 := physical c31340 f31340 t31340 check31340
theorem check31342 : FifthStrict.CornerKernel.rawCheck f31342 t31342 c31342.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31342 : StrictCut c31342 := physical c31342 f31342 t31342 check31342
theorem check31353 : FifthStrict.CornerKernel.rawCheck f31353 t31353 c31353.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31353 : StrictCut c31353 := physical c31353 f31353 t31353 check31353
theorem check31354 : FifthStrict.CornerKernel.rawCheck f31354 t31354 c31354.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31354 : StrictCut c31354 := physical c31354 f31354 t31354 check31354
theorem check31365 : FifthStrict.CornerKernel.rawCheck f31365 t31365 c31365.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31365 : StrictCut c31365 := physical c31365 f31365 t31365 check31365
theorem check31368 : FifthStrict.CornerKernel.rawCheck f31368 t31368 c31368.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31368 : StrictCut c31368 := physical c31368 f31368 t31368 check31368
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31287
  · exact area31288
  · exact area31295
  · exact area31309
  · exact area31314
  · exact area31316
  · exact area31317
  · exact area31326
  · exact area31327
  · exact area31330
  · exact area31331
  · exact area31336
  · exact area31340
  · exact area31342
  · exact area31353
  · exact area31354
  · exact area31365
  · exact area31368
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0561
