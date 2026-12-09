import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0458
def c9798 : Cut := ⟨9798,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9798 : AnnotatedLeaf := [⟨⟨25512606062090917,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5844774916895530,[0, 9, 6, 2, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36228590209432798,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4471622849508689,[6, 2, 7, 1, 11, 12, 0]⟩,.terminal⟩]
def t9798 : CornerProof.Search := .done
def c9820 : Cut := ⟨9820,[(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-6727251943384680,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9820 : AnnotatedLeaf := [⟨⟨19740507117837517,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29107796616730108,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1530301824332659,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21678988479027650,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9820 : CornerProof.Search := .done
def c9844 : Cut := ⟨9844,[(68384298269608258,70742377520284405),(342879461043628464,343100530973379353),(1768559438007110,3537118876014220),(-11558711371827934,-10878787173485114),(-6592706904516986,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9844 : AnnotatedLeaf := [⟨⟨14902999373109102,[0, 6, 2, 10, 1, 3, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27973152160563012,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨19520600743546252,[0, 9, 6, 2, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9660841760709568,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t9844 : CornerProof.Search := .done
def c9894 : Cut := ⟨9894,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f9894 : AnnotatedLeaf := [⟨⟨5337480879507533,[6, 2, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29079953231185836,[6, 2, 7, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨15569793054077740,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22070366873156825,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t9894 : CornerProof.Search := .done
def c9897 : Cut := ⟨9897,[(56593902016227524,61310060517579817),(88427971900355503,89312251619359058),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-7265432098855454),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f9897 : AnnotatedLeaf := [⟨⟨27076991075813919,[0, 8, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3417607878819448,[0, 8, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19845014964814282,[0, 9, 2, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21717980118480285,[2, 5, 10, 1, 4, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t9897 : CornerProof.Search := .done
def c9904 : Cut := ⟨9904,[(56593902016227524,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f9904 : AnnotatedLeaf := [⟨⟨28798838585423011,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5441341735854966,[0, 9, 8, 2, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16429994546508955,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21387419170141003,[0, 9, 8, 2, 10, 1, 3, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t9904 : CornerProof.Search := .done
def c9905 : Cut := ⟨9905,[(56593902016227524,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f9905 : AnnotatedLeaf := [⟨⟨24892340680225697,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨86441658902185,[0, 8, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27776123279745254,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19302688419054798,[2, 5, 10, 1, 4, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t9905 : CornerProof.Search := .done
def c9906 : Cut := ⟨9906,[(56593902016227524,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f9906 : AnnotatedLeaf := [⟨⟨28385864912719005,[0, 8, 2, 10, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12218327974759810,[0, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9721719186686947,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21731681963762171,[2, 5, 10, 11, 7, 0]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t9906 : CornerProof.Search := .done
def c9908 : Cut := ⟨9908,[(56593902016227524,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f9908 : AnnotatedLeaf := [⟨⟨25839290884537085,[0, 2, 5, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27132985690123497,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14116795537807899,[0, 8, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4968521925459452,[0, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t9908 : CornerProof.Search := .done
def c9912 : Cut := ⟨9912,[(56593902016227524,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f9912 : AnnotatedLeaf := [⟨⟨22053030132195873,[0, 9, 2, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18460230931010211,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21099889749164202,[2, 5, 10, 3, 4, 12, 0, 9, 8]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10444443225557648,[2, 5, 10, 3, 7, 12, 0, 9]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t9912 : CornerProof.Search := .done
def c9918 : Cut := ⟨9918,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f9918 : AnnotatedLeaf := [⟨⟨8628015765781974,[6, 2, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨14825022031548177,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36251585120555997,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12352971120041786,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t9918 : CornerProof.Search := .done
def c9919 : Cut := ⟨9919,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f9919 : AnnotatedLeaf := [⟨⟨11348684915675885,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11463409396525463,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨25502841753685855,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23742657972040730,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9919 : CornerProof.Search := .done
def c9920 : Cut := ⟨9920,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f9920 : AnnotatedLeaf := [⟨⟨10977643202918528,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15032842689994618,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25365035254522772,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨20682072890492016,[2, 7, 1, 8, 5, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩]
def t9920 : CornerProof.Search := .done
def c9925 : Cut := ⟨9925,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f9925 : AnnotatedLeaf := [⟨⟨28064048852274186,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨26715957985121324,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨13111713590082353,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨4165873610450071,[6, 2, 7, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩]
def t9925 : CornerProof.Search := .done
def c9929 : Cut := ⟨9929,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f9929 : AnnotatedLeaf := [⟨⟨33784234958254265,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨228182765427273,[0, 6, 2, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨28440704993179917,[6, 2, 7, 10, 1, 11, 5, 0]⟩,.terminal⟩,⟨⟨9604471321066479,[6, 2, 7, 10, 1, 3, 4, 0]⟩,.terminal⟩]
def t9929 : CornerProof.Search := .done
def c9930 : Cut := ⟨9930,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f9930 : AnnotatedLeaf := [⟨⟨4860837831950074,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15604198305875643,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8630234995563154,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42962322904539063,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9930 : CornerProof.Search := .done
def c9932 : Cut := ⟨9932,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f9932 : AnnotatedLeaf := [⟨⟨4860837831950074,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15604198305875643,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8630234995563154,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42962322904539063,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9932 : CornerProof.Search := .done
def c9933 : Cut := ⟨9933,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f9933 : AnnotatedLeaf := [⟨⟨28064048852274186,[0, 6, 2, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨26715957985121324,[0, 6, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨13111713590082353,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨4165873610450071,[6, 2, 7, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩]
def t9933 : CornerProof.Search := .done
def cuts : List Cut := [c9798,c9820,c9844,c9894,c9897,c9904,c9905,c9906,c9908,c9912,c9918,c9919,c9920,c9925,c9929,c9930,c9932,c9933]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9798,t9798,c9798.box),(f9820,t9820,c9820.box),(f9844,t9844,c9844.box),(f9894,t9894,c9894.box),(f9897,t9897,c9897.box),(f9904,t9904,c9904.box),(f9905,t9905,c9905.box),(f9906,t9906,c9906.box),(f9908,t9908,c9908.box),(f9912,t9912,c9912.box),(f9918,t9918,c9918.box),(f9919,t9919,c9919.box),(f9920,t9920,c9920.box),(f9925,t9925,c9925.box),(f9929,t9929,c9929.box),(f9930,t9930,c9930.box),(f9932,t9932,c9932.box),(f9933,t9933,c9933.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9798 : FifthStrict.CornerKernel.rawCheck f9798 t9798 c9798.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9798 : StrictCut c9798 := physical c9798 f9798 t9798 check9798
theorem check9820 : FifthStrict.CornerKernel.rawCheck f9820 t9820 c9820.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9820 : StrictCut c9820 := physical c9820 f9820 t9820 check9820
theorem check9844 : FifthStrict.CornerKernel.rawCheck f9844 t9844 c9844.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9844 : StrictCut c9844 := physical c9844 f9844 t9844 check9844
theorem check9894 : FifthStrict.CornerKernel.rawCheck f9894 t9894 c9894.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9894 : StrictCut c9894 := physical c9894 f9894 t9894 check9894
theorem check9897 : FifthStrict.CornerKernel.rawCheck f9897 t9897 c9897.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9897 : StrictCut c9897 := physical c9897 f9897 t9897 check9897
theorem check9904 : FifthStrict.CornerKernel.rawCheck f9904 t9904 c9904.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9904 : StrictCut c9904 := physical c9904 f9904 t9904 check9904
theorem check9905 : FifthStrict.CornerKernel.rawCheck f9905 t9905 c9905.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9905 : StrictCut c9905 := physical c9905 f9905 t9905 check9905
theorem check9906 : FifthStrict.CornerKernel.rawCheck f9906 t9906 c9906.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9906 : StrictCut c9906 := physical c9906 f9906 t9906 check9906
theorem check9908 : FifthStrict.CornerKernel.rawCheck f9908 t9908 c9908.box = true := check_of_batch batchCheckOK 8 rfl
theorem area9908 : StrictCut c9908 := physical c9908 f9908 t9908 check9908
theorem check9912 : FifthStrict.CornerKernel.rawCheck f9912 t9912 c9912.box = true := check_of_batch batchCheckOK 9 rfl
theorem area9912 : StrictCut c9912 := physical c9912 f9912 t9912 check9912
theorem check9918 : FifthStrict.CornerKernel.rawCheck f9918 t9918 c9918.box = true := check_of_batch batchCheckOK 10 rfl
theorem area9918 : StrictCut c9918 := physical c9918 f9918 t9918 check9918
theorem check9919 : FifthStrict.CornerKernel.rawCheck f9919 t9919 c9919.box = true := check_of_batch batchCheckOK 11 rfl
theorem area9919 : StrictCut c9919 := physical c9919 f9919 t9919 check9919
theorem check9920 : FifthStrict.CornerKernel.rawCheck f9920 t9920 c9920.box = true := check_of_batch batchCheckOK 12 rfl
theorem area9920 : StrictCut c9920 := physical c9920 f9920 t9920 check9920
theorem check9925 : FifthStrict.CornerKernel.rawCheck f9925 t9925 c9925.box = true := check_of_batch batchCheckOK 13 rfl
theorem area9925 : StrictCut c9925 := physical c9925 f9925 t9925 check9925
theorem check9929 : FifthStrict.CornerKernel.rawCheck f9929 t9929 c9929.box = true := check_of_batch batchCheckOK 14 rfl
theorem area9929 : StrictCut c9929 := physical c9929 f9929 t9929 check9929
theorem check9930 : FifthStrict.CornerKernel.rawCheck f9930 t9930 c9930.box = true := check_of_batch batchCheckOK 15 rfl
theorem area9930 : StrictCut c9930 := physical c9930 f9930 t9930 check9930
theorem check9932 : FifthStrict.CornerKernel.rawCheck f9932 t9932 c9932.box = true := check_of_batch batchCheckOK 16 rfl
theorem area9932 : StrictCut c9932 := physical c9932 f9932 t9932 check9932
theorem check9933 : FifthStrict.CornerKernel.rawCheck f9933 t9933 c9933.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9933 : StrictCut c9933 := physical c9933 f9933 t9933 check9933
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9798
  · exact area9820
  · exact area9844
  · exact area9894
  · exact area9897
  · exact area9904
  · exact area9905
  · exact area9906
  · exact area9908
  · exact area9912
  · exact area9918
  · exact area9919
  · exact area9920
  · exact area9925
  · exact area9929
  · exact area9930
  · exact area9932
  · exact area9933
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0458
