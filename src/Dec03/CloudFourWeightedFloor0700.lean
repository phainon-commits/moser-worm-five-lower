import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0700
def c33080 : Cut := ⟨33080,[(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33080 : AnnotatedLeaf := [⟨⟨18428069195293117,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2846895596555602,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19615520410732563,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13756519240948494,[0, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨17410589594398157,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩]
def t33080 : CornerProof.Search := .done
def c33084 : Cut := ⟨33084,[(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(0,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33084 : AnnotatedLeaf := [⟨⟨4740211176264745,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨116554959563089,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35979702018516296,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10909971228406588,[2, 10, 1, 4, 5, 12, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20311154655177215,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33084 : CornerProof.Search := .done
def c33096 : Cut := ⟨33096,[(62489100142917890,63078619955586927),(333815593923842024,334257733783343802),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-5112711476972357),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33096 : AnnotatedLeaf := [⟨⟨7833275347205967,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4823536790874313,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨20314778852806441,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32641294399811688,[2, 7, 10, 1, 3, 4, 5, 12, 0, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6444708647229524,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33096 : CornerProof.Search := .done
def c33099 : Cut := ⟨33099,[(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33099 : AnnotatedLeaf := [⟨⟨13892175516002643,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6156379689844460,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨11290205194791433,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18257236060154314,[0, 9, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22461597577135083,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t33099 : CornerProof.Search := .done
def c33110 : Cut := ⟨33110,[(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5919981710178518,-5381801554707744),(-339962099171410,0),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33110 : AnnotatedLeaf := [⟨⟨9043888387551719,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨21226314746946042,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4888615457990943,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15715156912630886,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21183618532808343,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33110 : CornerProof.Search := .done
def c33111 : Cut := ⟨33111,[(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,-1019886297514230),(-5381801554707744,-4880924895094463),(0,679924198342819),(-1614540466412324,-325461093839228)]⟩
def f33111 : AnnotatedLeaf := [⟨⟨7416158282953912,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11870848025737630,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨21767905676573008,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨17351332239307533,[0, 9, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13651349813355851,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33111 : CornerProof.Search := .done
def c33112 : Cut := ⟨33112,[(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33112 : AnnotatedLeaf := [⟨⟨13892175516002643,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6156379689844460,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨11290205194791433,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18257236060154314,[0, 9, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22461597577135083,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t33112 : CornerProof.Search := .done
def c33114 : Cut := ⟨33114,[(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33114 : AnnotatedLeaf := [⟨⟨7416158282953912,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11870848025737630,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨21767905676573008,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨17351332239307533,[0, 9, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13651349813355851,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33114 : CornerProof.Search := .done
def c33116 : Cut := ⟨33116,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33116 : AnnotatedLeaf := [⟨⟨9043888387551719,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨21226314746946042,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨4888615457990943,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15715156912630886,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21183618532808343,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33116 : CornerProof.Search := .done
def c33120 : Cut := ⟨33120,[(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33120 : AnnotatedLeaf := [⟨⟨9043888387551719,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21226314746946042,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4888615457990943,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15715156912630886,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21183618532808343,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33120 : CornerProof.Search := .done
def c33121 : Cut := ⟨33121,[(64847179393594037,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33121 : AnnotatedLeaf := [⟨⟨7416158282953912,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11870848025737630,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21767905676573008,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨17351332239307533,[0, 9, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13651349813355851,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33121 : CornerProof.Search := .done
def c33123 : Cut := ⟨33123,[(64847179393594037,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33123 : AnnotatedLeaf := [⟨⟨7416158282953912,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11870848025737630,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨21767905676573008,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨17351332239307533,[0, 9, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13651349813355851,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33123 : CornerProof.Search := .done
def c33124 : Cut := ⟨33124,[(64847179393594037,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33124 : AnnotatedLeaf := [⟨⟨7416158282953912,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11870848025737630,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21767905676573008,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17351332239307533,[0, 9, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13651349813355851,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33124 : CornerProof.Search := .done
def c33133 : Cut := ⟨33133,[(56593902016227524,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-679924198342820,0),(-4305441243766195,0)]⟩
def f33133 : AnnotatedLeaf := [⟨⟨8270495095433767,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38960796597246035,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9850378237014450,[0, 9, 6, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6682770646469877,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨8293153461763805,[0, 7, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t33133 : CornerProof.Search := .done
def c33162 : Cut := ⟨33162,[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33162 : AnnotatedLeaf := [⟨⟨10432098473106702,[7, 10, 11, 4, 0, 2]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨7398408119641767,[0, 6, 7, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨8002442502937338,[0, 7, 8, 3, 1, 5, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20419940261691366,[0, 9, 7, 10, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25804704680550761,[0, 9, 6, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t33162 : CornerProof.Search := .done
def c33173 : Cut := ⟨33173,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f33173 : AnnotatedLeaf := [⟨⟨5246373995703443,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4764665087968108,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32337284130837600,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9264801559811684,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨20444469263607099,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33173 : CornerProof.Search := .done
def c33174 : Cut := ⟨33174,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4574531321501583),(679924198342819,1019886297514229),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f33174 : AnnotatedLeaf := [⟨⟨3404792006791846,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨8656790957154704,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨8987060526301677,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨15739364661347928,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨35269585886331778,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩]
def t33174 : CornerProof.Search := .done
def c33183 : Cut := ⟨33183,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6996342021120067,-6458161865649292),(-169981049585705,0),(-2152720621883098,0)]⟩
def f33183 : AnnotatedLeaf := [⟨⟨14399149026305917,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7051441213637696,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14717735825355340,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨10557867282779475,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25331400689849506,[2, 7, 1, 5, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def t33183 : CornerProof.Search := .done
def cuts : List Cut := [c33080,c33084,c33096,c33099,c33110,c33111,c33112,c33114,c33116,c33120,c33121,c33123,c33124,c33133,c33162,c33173,c33174,c33183]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33080,t33080,c33080.box),(f33084,t33084,c33084.box),(f33096,t33096,c33096.box),(f33099,t33099,c33099.box),(f33110,t33110,c33110.box),(f33111,t33111,c33111.box),(f33112,t33112,c33112.box),(f33114,t33114,c33114.box),(f33116,t33116,c33116.box),(f33120,t33120,c33120.box),(f33121,t33121,c33121.box),(f33123,t33123,c33123.box),(f33124,t33124,c33124.box),(f33133,t33133,c33133.box),(f33162,t33162,c33162.box),(f33173,t33173,c33173.box),(f33174,t33174,c33174.box),(f33183,t33183,c33183.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33080 : FifthStrict.CornerKernel.rawCheck f33080 t33080 c33080.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33080 : StrictCut c33080 := physical c33080 f33080 t33080 check33080
theorem check33084 : FifthStrict.CornerKernel.rawCheck f33084 t33084 c33084.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33084 : StrictCut c33084 := physical c33084 f33084 t33084 check33084
theorem check33096 : FifthStrict.CornerKernel.rawCheck f33096 t33096 c33096.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33096 : StrictCut c33096 := physical c33096 f33096 t33096 check33096
theorem check33099 : FifthStrict.CornerKernel.rawCheck f33099 t33099 c33099.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33099 : StrictCut c33099 := physical c33099 f33099 t33099 check33099
theorem check33110 : FifthStrict.CornerKernel.rawCheck f33110 t33110 c33110.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33110 : StrictCut c33110 := physical c33110 f33110 t33110 check33110
theorem check33111 : FifthStrict.CornerKernel.rawCheck f33111 t33111 c33111.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33111 : StrictCut c33111 := physical c33111 f33111 t33111 check33111
theorem check33112 : FifthStrict.CornerKernel.rawCheck f33112 t33112 c33112.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33112 : StrictCut c33112 := physical c33112 f33112 t33112 check33112
theorem check33114 : FifthStrict.CornerKernel.rawCheck f33114 t33114 c33114.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33114 : StrictCut c33114 := physical c33114 f33114 t33114 check33114
theorem check33116 : FifthStrict.CornerKernel.rawCheck f33116 t33116 c33116.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33116 : StrictCut c33116 := physical c33116 f33116 t33116 check33116
theorem check33120 : FifthStrict.CornerKernel.rawCheck f33120 t33120 c33120.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33120 : StrictCut c33120 := physical c33120 f33120 t33120 check33120
theorem check33121 : FifthStrict.CornerKernel.rawCheck f33121 t33121 c33121.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33121 : StrictCut c33121 := physical c33121 f33121 t33121 check33121
theorem check33123 : FifthStrict.CornerKernel.rawCheck f33123 t33123 c33123.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33123 : StrictCut c33123 := physical c33123 f33123 t33123 check33123
theorem check33124 : FifthStrict.CornerKernel.rawCheck f33124 t33124 c33124.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33124 : StrictCut c33124 := physical c33124 f33124 t33124 check33124
theorem check33133 : FifthStrict.CornerKernel.rawCheck f33133 t33133 c33133.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33133 : StrictCut c33133 := physical c33133 f33133 t33133 check33133
theorem check33162 : FifthStrict.CornerKernel.rawCheck f33162 t33162 c33162.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33162 : StrictCut c33162 := physical c33162 f33162 t33162 check33162
theorem check33173 : FifthStrict.CornerKernel.rawCheck f33173 t33173 c33173.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33173 : StrictCut c33173 := physical c33173 f33173 t33173 check33173
theorem check33174 : FifthStrict.CornerKernel.rawCheck f33174 t33174 c33174.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33174 : StrictCut c33174 := physical c33174 f33174 t33174 check33174
theorem check33183 : FifthStrict.CornerKernel.rawCheck f33183 t33183 c33183.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33183 : StrictCut c33183 := physical c33183 f33183 t33183 check33183
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33080
  · exact area33084
  · exact area33096
  · exact area33099
  · exact area33110
  · exact area33111
  · exact area33112
  · exact area33114
  · exact area33116
  · exact area33120
  · exact area33121
  · exact area33123
  · exact area33124
  · exact area33133
  · exact area33162
  · exact area33173
  · exact area33174
  · exact area33183
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0700
