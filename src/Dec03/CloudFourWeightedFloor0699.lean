import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0699
def c33011 : Cut := ⟨33011,[(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2959990855089260),(-2719696793371279,-1359848396685640),(-6178622355914495,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33011 : AnnotatedLeaf := [⟨⟨15055000745394250,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30326922302569072,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨5873824852155727,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5572415358528670,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15229430779280215,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33011 : CornerProof.Search := .done
def c33012 : Cut := ⟨33012,[(63668139768255964,66026219018932111),(337794852659358022,338679132378361577),(4421398595017775,5305678314021330),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,679924198342819),(-1614540466412324,-1076360310941549)]⟩
def f33012 : AnnotatedLeaf := [⟨⟨23844433607326717,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨8268474096093785,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15473242059450211,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14271031791427135,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10200412483630086,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33012 : CornerProof.Search := .done
def c33020 : Cut := ⟨33020,[(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-3399620991714099,-2719696793371279),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33020 : AnnotatedLeaf := [⟨⟨3604728771817004,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7896269745405311,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨22233409191215474,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨30927462715514260,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨7395723613975884,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t33020 : CornerProof.Search := .done
def c33025 : Cut := ⟨33025,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33025 : AnnotatedLeaf := [⟨⟨3604728771817004,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7896269745405311,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨22233409191215474,[6, 2, 7, 10, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨30927462715514260,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7395723613975884,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t33025 : CornerProof.Search := .done
def c33026 : Cut := ⟨33026,[(63668139768255964,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33026 : AnnotatedLeaf := [⟨⟨13376290988933520,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨837511652502375,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8199171480048709,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨30047400261098954,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19597219655344375,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33026 : CornerProof.Search := .done
def c33029 : Cut := ⟨33029,[(65731459112597592,66026219018932111),(338236992518859799,338679132378361577),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-3399620991714099,-2719696793371279),(-7130887059987761,-6996342021120067),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f33029 : AnnotatedLeaf := [⟨⟨3604728771817004,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7896269745405311,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨22233409191215474,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨30927462715514260,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨7395723613975884,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t33029 : CornerProof.Search := .done
def c33033 : Cut := ⟨33033,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33033 : AnnotatedLeaf := [⟨⟨23100630045624499,[0, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4786901480262795,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨322913137314047,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨24163537708162325,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19683611666564268,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33033 : CornerProof.Search := .done
def c33034 : Cut := ⟨33034,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33034 : AnnotatedLeaf := [⟨⟨11961798052030190,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1397360896992001,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11328491135214532,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨41530736782977370,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5839207170713840,[6, 2, 7, 10, 1, 11, 5, 0]⟩,.terminal⟩]
def t33034 : CornerProof.Search := .done
def c33049 : Cut := ⟨33049,[(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33049 : AnnotatedLeaf := [⟨⟨32622849208363753,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1837357391041967,[2, 7, 10, 1, 5, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨6746818102181767,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16893872441829926,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13956696894510521,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33049 : CornerProof.Search := .done
def c33050 : Cut := ⟨33050,[(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33050 : AnnotatedLeaf := [⟨⟨6266653539550215,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21759343094432824,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9137036095580080,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14796721642459284,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20097839665905531,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33050 : CornerProof.Search := .done
def c33051 : Cut := ⟨33051,[(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33051 : AnnotatedLeaf := [⟨⟨6266653539550215,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21759343094432824,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9137036095580080,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14796721642459284,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20097839665905531,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33051 : CornerProof.Search := .done
def c33061 : Cut := ⟨33061,[(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(3739583090885507,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33061 : AnnotatedLeaf := [⟨⟨12483756937773561,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20456229670571736,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17635348453551776,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13147249283838066,[0, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8335009692192795,[0, 9, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t33061 : CornerProof.Search := .done
def c33063 : Cut := ⟨33063,[(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33063 : AnnotatedLeaf := [⟨⟨12483756937773561,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20456229670571736,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17635348453551776,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13147249283838066,[0, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8335009692192795,[0, 9, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t33063 : CornerProof.Search := .done
def c33064 : Cut := ⟨33064,[(60720540704910780,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33064 : AnnotatedLeaf := [⟨⟨5463042667469979,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨197241954926085,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22667041393175142,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30060982150765399,[0, 9, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13669285871591328,[0, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33064 : CornerProof.Search := .done
def c33067 : Cut := ⟨33067,[(61310060517579817,62489100142917890),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33067 : AnnotatedLeaf := [⟨⟨2294075065064502,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6774734216143642,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21773715226261007,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24874734174881329,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16340335355577453,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33067 : CornerProof.Search := .done
def c33073 : Cut := ⟨33073,[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(3739583090885507,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33073 : AnnotatedLeaf := [⟨⟨4740211176264745,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨116554959563089,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35979702018516296,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10909971228406588,[2, 10, 1, 4, 5, 12, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20311154655177215,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33073 : CornerProof.Search := .done
def c33074 : Cut := ⟨33074,[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33074 : AnnotatedLeaf := [⟨⟨4740211176264745,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨116554959563089,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35979702018516296,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10909971228406588,[2, 10, 1, 4, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20311154655177215,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33074 : CornerProof.Search := .done
def c33075 : Cut := ⟨33075,[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33075 : AnnotatedLeaf := [⟨⟨4740211176264745,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨116554959563089,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35979702018516296,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10909971228406588,[2, 10, 1, 4, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20311154655177215,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33075 : CornerProof.Search := .done
def cuts : List Cut := [c33011,c33012,c33020,c33025,c33026,c33029,c33033,c33034,c33049,c33050,c33051,c33061,c33063,c33064,c33067,c33073,c33074,c33075]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33011,t33011,c33011.box),(f33012,t33012,c33012.box),(f33020,t33020,c33020.box),(f33025,t33025,c33025.box),(f33026,t33026,c33026.box),(f33029,t33029,c33029.box),(f33033,t33033,c33033.box),(f33034,t33034,c33034.box),(f33049,t33049,c33049.box),(f33050,t33050,c33050.box),(f33051,t33051,c33051.box),(f33061,t33061,c33061.box),(f33063,t33063,c33063.box),(f33064,t33064,c33064.box),(f33067,t33067,c33067.box),(f33073,t33073,c33073.box),(f33074,t33074,c33074.box),(f33075,t33075,c33075.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33011 : FifthStrict.CornerKernel.rawCheck f33011 t33011 c33011.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33011 : StrictCut c33011 := physical c33011 f33011 t33011 check33011
theorem check33012 : FifthStrict.CornerKernel.rawCheck f33012 t33012 c33012.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33012 : StrictCut c33012 := physical c33012 f33012 t33012 check33012
theorem check33020 : FifthStrict.CornerKernel.rawCheck f33020 t33020 c33020.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33020 : StrictCut c33020 := physical c33020 f33020 t33020 check33020
theorem check33025 : FifthStrict.CornerKernel.rawCheck f33025 t33025 c33025.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33025 : StrictCut c33025 := physical c33025 f33025 t33025 check33025
theorem check33026 : FifthStrict.CornerKernel.rawCheck f33026 t33026 c33026.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33026 : StrictCut c33026 := physical c33026 f33026 t33026 check33026
theorem check33029 : FifthStrict.CornerKernel.rawCheck f33029 t33029 c33029.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33029 : StrictCut c33029 := physical c33029 f33029 t33029 check33029
theorem check33033 : FifthStrict.CornerKernel.rawCheck f33033 t33033 c33033.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33033 : StrictCut c33033 := physical c33033 f33033 t33033 check33033
theorem check33034 : FifthStrict.CornerKernel.rawCheck f33034 t33034 c33034.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33034 : StrictCut c33034 := physical c33034 f33034 t33034 check33034
theorem check33049 : FifthStrict.CornerKernel.rawCheck f33049 t33049 c33049.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33049 : StrictCut c33049 := physical c33049 f33049 t33049 check33049
theorem check33050 : FifthStrict.CornerKernel.rawCheck f33050 t33050 c33050.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33050 : StrictCut c33050 := physical c33050 f33050 t33050 check33050
theorem check33051 : FifthStrict.CornerKernel.rawCheck f33051 t33051 c33051.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33051 : StrictCut c33051 := physical c33051 f33051 t33051 check33051
theorem check33061 : FifthStrict.CornerKernel.rawCheck f33061 t33061 c33061.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33061 : StrictCut c33061 := physical c33061 f33061 t33061 check33061
theorem check33063 : FifthStrict.CornerKernel.rawCheck f33063 t33063 c33063.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33063 : StrictCut c33063 := physical c33063 f33063 t33063 check33063
theorem check33064 : FifthStrict.CornerKernel.rawCheck f33064 t33064 c33064.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33064 : StrictCut c33064 := physical c33064 f33064 t33064 check33064
theorem check33067 : FifthStrict.CornerKernel.rawCheck f33067 t33067 c33067.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33067 : StrictCut c33067 := physical c33067 f33067 t33067 check33067
theorem check33073 : FifthStrict.CornerKernel.rawCheck f33073 t33073 c33073.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33073 : StrictCut c33073 := physical c33073 f33073 t33073 check33073
theorem check33074 : FifthStrict.CornerKernel.rawCheck f33074 t33074 c33074.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33074 : StrictCut c33074 := physical c33074 f33074 t33074 check33074
theorem check33075 : FifthStrict.CornerKernel.rawCheck f33075 t33075 c33075.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33075 : StrictCut c33075 := physical c33075 f33075 t33075 check33075
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33011
  · exact area33012
  · exact area33020
  · exact area33025
  · exact area33026
  · exact area33029
  · exact area33033
  · exact area33034
  · exact area33049
  · exact area33050
  · exact area33051
  · exact area33061
  · exact area33063
  · exact area33064
  · exact area33067
  · exact area33073
  · exact area33074
  · exact area33075
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0699
